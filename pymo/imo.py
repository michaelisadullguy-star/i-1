"""
imo.py -- loader / driver for i-1 programs.

A file is read in the notation chosen by its extension (x.bin.imo, x.hum.imo, x.imo = spec) or by section headers
(@bin  @spec  @hum on a line of their own).  Every section is translated to spec statements, the whole program is
checked by the class checker, and the definitions are run by imo_core (lazy, call-by-need).

A symbol that the program defines by  (sym "x")  is a FREE PARAMETER (docs/predicates.md §2): its class must be a number class, a
statement about it is simplified by lib/solve.imo, and its value cannot be demanded (DemandError).  A symbol defined by  (unknown "x")
is a placeholder: demanding it ends the run with  x unknown  (PlaceholderError).  A declaration with no definition is an error.
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import imo_core
from imo_core import Th, done, to_bool, to_list, to_pair, stream_nth, list_value, run_big, CONS_TH, NIL_TH, Refused, Undefined, Halted
import syntax, layers, hum, quote
from classes import ClassError, Checker, DemandError, PlaceholderError, applied_to, base_name, chain, undigit, BOTTOM, CODED, K, PROP, PARAM

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SYMBOL = '((sym …) in …)'                     # stands for an ascribed name in the estimate of _free

def _manifest():
    """the prelude files, in loading order: lib/MANIFEST (one file name per line, ⍝ starts a comment) — the list every core shares"""
    with open(os.path.join(ROOT, 'lib', 'MANIFEST'), encoding='utf-8', newline='') as f:
        names = [ln.strip() for ln in f.read().split('\n')]
    return [os.path.join(ROOT, 'lib', n) for n in names if n and not n.startswith('⍝')]
PRELUDE = _manifest()
# the modules that implement the primitive operations of the calculus (docs/spec §10.1, §10.5): their functions are total, and an application
# of one of them is a single step of a run
PRIMITIVE_MODULES = {'logic.imo', 'number.imo', 'algebra.imo', 'arith.imo', 'text.imo', 'code.imo', 'verdict.imo', 'class.imo', 'prove.imo'}
QUOTE, EMBED = '<quote>', '<embed>'           # the 'files' of the statements the checker adds: the table of definitions, embedded symbols

def last_state(text):
    """the last complete state of a trace, if the text is a trace"""
    if not text.startswith('@state '): return None
    end = text.rfind('\n@end')
    start = text.rfind('@state ', 0, end) if end >= 0 else -1
    return None if start < 0 else text[start:end].partition('\n')[2]

def rename(t, m):
    """a term with some names replaced"""
    if t[0] == 'var': return ('var', m.get(t[1], t[1]))
    if t[0] == 'app': return ('app', rename(t[1], m), [rename(a, m) for a in t[2]])
    if t[0] == 'lam': return ('lam', [(m.get(p, p), None if c is None else rename_class(c, m)) for p, c in t[1]], rename(t[2], m))
    return t

def rename_class(c, m): return ('K', m.get(c[1], c[1]), tuple(rename_class(a, m) for a in c[2])) if c[0] == 'K' else c

def rename_statement(s, m):
    if s[0] == 'def': return ('def', m.get(s[1], s[1]), [m.get(p, p) for p in s[2]], rename(s[3], m))
    if s[0] == 'decl': return ('decl', m.get(s[1], s[1]), rename_class(s[2], m))
    return ('fact', rename(s[1], m))

def binders(t):
    """the names that the lambdas of a term bind"""
    if t[0] == 'app': return set().union(binders(t[1]), *map(binders, t[2]))
    if t[0] == 'lam': return {p for p, _ in t[1]} | binders(t[2])
    return set()

def read_text(path):
    """the text of a file, verbatim: a carriage return is whitespace, or a character inside a literal"""
    try: data = open(path, 'rb').read()
    except FileNotFoundError: raise ValueError(f"{path}: the file does not exist")
    except IsADirectoryError: raise ValueError(f"{path}: this is a directory, not a file")
    except PermissionError: raise ValueError(f"{path}: the file may not be read")
    except OSError: raise ValueError(f"{path}: the file could not be read")
    try: return data.decode('utf-8')
    except UnicodeDecodeError as e: raise ValueError(f"{path}: the file is not a text in UTF-8: byte {e.start} (counted from 0) is {data[e.start]}")

def made_by_data(st):
    """the names that  data T = K(…) | …  defines besides T:  K, is_K, K_1, …  (they stand in the record of T), with the name of the record"""
    args = lambda t, f: t[2] if t[0] == 'app' and t[1] == ('var', f) else None
    out, xs = {}, args(st[3], 'dataᴷ') if st[0] == 'def' else None
    rest = args(xs[-1], '∷') if xs else None
    while rest:
        con = args(rest[0], '⊗')
        if con and con[0][0] == 'str':
            k, n, field = con[0][1], 0, args(con[1], '∷')
            out[k] = out['is_' + k] = st[1]
            while field: n += 1; out[f'{k}_{n}'] = st[1]; field = args(field[1], '∷')
        rest = args(rest[1], '∷')
    return out


class Program:
    def __init__(self, doc1=None, doc2=None):
        self.doc1 = layers.Doc1.parse(open(doc1 or os.path.join(ROOT, 'docs', 'doc1.sbl'), encoding='utf-8', newline='').read())
        self.doc2 = hum.Doc2.parse(open(doc2 or os.path.join(ROOT, 'docs', 'doc2.sbl'), encoding='utf-8', newline='').read())
        import re as _re
        for e in self.doc2.entries:                      # a bin symbol on the right of doc 2 means the spec symbol that doc 1 gives that code to
            e['rhs'] = [self.doc1.b2s.get(x, x) if _re.fullmatch(r'\.[01]+\.', x) else x for x in e['rhs']]
        self.hum = hum.Hum(self.doc2)
        self.statements = []          # (file, statement, trusted)
        self.checker = Checker()
        self.checker.overloads = self.doc2.overload_table()
        self.checker.human = self.hum_name
        self.checker.class_names = {e['hum']: e['rhs'][0] for e in self.doc2.entries if e['role'] == 'class' and len(e['rhs']) == 1}
        self.human = {}               # spec symbol -> its human name: the first entry of doc 2 counts
        for e in self.doc2.entries:
            if e['role'] in ('value', 'infixl', 'infixr', 'infix', 'prefix'):
                for x in e['rhs']: self.human.setdefault(x, e['hum'])
        self.resolved = []
        self.errors = []
        self.machine = None
        self.notation_of = {}         # defined symbol -> the notation of the section that defines it
        self.out_mode = None          # set by an  @out bin|spec|hum  line
        self.system = None            # set by an  @system NAME  line: the file and the name of the axiomatic system in force

    def add_text(self, text, name='<text>', trusted=False, notation='spec'):
        state = last_state(text)
        if state is not None: return self.add_state(state, name)
        lines = []
        for ln in text.split('\n'):
            w = ln.split()
            if len(w) == 2 and w[0] == '@system':
                if self.system: raise ClassError(f"{name}: a program installs at most one system: {self.system[1]} is in force")
                self.system = (name, w[1]); lines.append(''); continue
            if len(w) == 2 and w[0] == '@notation':          # docs/spec, section 18.3, M3
                if w[1] == '1': raise ClassError(f"{name} is written for the notation 1, in which != is the inequality; now /= is the inequality and != compares the codes: write /= for !=, then say @notation 2")
                if w[1] != '2': raise ClassError(f"{name}: @notation takes 1 or 2, not {w[1]}")
                lines.append(''); continue
            if len(w) == 2 and w[0] == '@out':
                if w[1] not in ('bin', 'spec', 'hum'): raise ClassError(f"{name}: @out takes bin, spec or hum, not {w[1]}")
                self.out_mode = w[1]; lines.append('')
            else: lines.append(ln)
        text = '\n'.join(lines)
        for mode, chunk in layers.split_sections(text, notation):
            if mode == 'spec': sts = syntax.parse_statements(chunk)
            elif mode == 'bin': sts = syntax.parse_statements(layers.bin_to_spec_text(chunk, self.doc1))
            else: sts = self.hum.statements(chunk)
            for st in sts:
                self.statements.append((name, st, trusted))
                if st[0] == 'def' and not trusted: self.notation_of[st[1]] = mode

    def add_state(self, state, name):
        """a state of a trace (docs/spec Definition 10.12): a program of the core calculus, which is not class-checked again"""
        text, _, symbols = state.partition('\n@symbols')
        for ln in symbols.split('\n'):
            if ' := ' in ln:
                a, b = ln.split(' := '); self.doc1.s2b[a] = b; self.doc1.b2s[b] = a; self.doc1.local[a] = b
        lines = []
        for ln in text.split('\n'):
            if ln.startswith('@out '): self.out_mode = ln[5:]
            else: lines.append(ln)
        for st in syntax.parse_statements(layers.bin_to_spec_text('\n'.join(lines), self.doc1)): self.statements.append((name, st, False))
        self.checker.unchecked = True

    def add_file(self, path, trusted=False):
        local = path.rsplit('.imo', 1)[0].replace('.bin', '').replace('.hum', '').replace('.spec', '') + '.sbl'
        text = read_text(path)
        uses_bin = layers.default_notation(path) == 'bin' or '\n@bin' in '\n' + text
        if uses_bin and os.path.exists(local):          # program-local symbol table of a bin program (same line format as doc 1)
            for line in open(local, encoding='utf-8', newline='').read().split('\n'):
                if ' := ' in line and not line.startswith('⍝'):
                    a, b = [x.strip() for x in line.split(' := ')]
                    if a in self.doc1.s2b: continue
                    if b in self.doc1.b2s:
                        raise ClassError(f"{os.path.basename(local)}: local code {b} for {a} is already doc 1's code for {self.doc1.b2s[b]}"
                                           " (doc 1 grew: regenerate the local table with  i1.py translate … --to bin)")
                    self.doc1.s2b[a] = b; self.doc1.b2s[b] = a
        self.add_text(text, path, trusted, layers.default_notation(path))

    def check(self, collect=False):
        self.errors, self.resolved = [], []
        self.statements = [x for x in self.statements if x[0] not in (QUOTE, EMBED)]
        self._free()
        made = {}                                        # the functions that a class declaration makes -> the record of the class
        C, out, own, duties = self.checker, [], False, []      # duties: the definition with a specification, its message, the name of its statement
        C.duties = []
        def symbols():                                   # the symbols of the embedded declarations of a statement are declared in front of it
            for n, D in C.embedded:
                for s in (('decl', n, D), ('def', n, [], ('app', ('var', 'sym'), [('str', base_name(n))]))):
                    out.append((EMBED, s, False)); self.resolved.append(s)
            C.embedded = []
        for fname, st, trusted in self.statements:
            C.embedded = []
            if not trusted and not own:                  # the first statement of the program itself
                own = True
                try: self._install()
                except ClassError as e:
                    if not collect: raise
                    self.errors.append((self.system[0], '@system', str(e)))
            if not trusted: made.update(made_by_data(st))
            try:
                r = C.check_statement(st, trusted)
                symbols()
                for text, holds in C.duties:             # the statement that the domain of a specification is inside the declared one
                    name, C.duties = f'⊆‹{len(duties) + 1}›', []
                    new = [C.check_statement(s, False) for s in (('decl', name, PROP), ('def', name, [], holds))]
                    symbols()
                    for s in new: out.append((EMBED, s, False)); self.resolved.append(s)
                    duties.append((st[1], text, name))
            except ClassError as e:
                what = st[1] if st[0] in ('def', 'decl') else syntax.pp_statement(st)
                if not collect: raise ClassError(f"{os.path.basename(fname)}: {what}: {e}")
                error = (fname, made.get(what, what), str(e))
                if error not in self.errors: self.errors.append(error)      # one mistake in a class declaration is one error, not one for each function that it makes
                r = None
            out.append((fname, st, trusted)); self.resolved.append(r)
        self.statements = out
        order = {st[1]: k for k, (f, st, t) in reversed(list(enumerate(out))) if st[0] == 'decl' and st[1] in C.free}
        C.free = {n: C.free[n] for n in sorted(C.free, key=lambda n: order.get(n, len(out)))}         # in declaration order
        C.settle_taint([(r[1], r[2], r[3]) for (f, st, t), r in zip(self.statements, self.resolved)
                        if not t and r is not None and r[0] == 'def'])
        self._statement_main()
        if not self.errors and not C.unchecked: self._ground_main(collect)
        if not self.errors: self._specified_main(duties)
        if not self.errors: self._codes()
        own = lambda k: not self.statements[k][2] and quote.ENV not in C.sigs      # (a translated program has its table already)
        if not self.errors and not C.unchecked and any(r is not None and r[0] == 'def' and (quote.Quoter.has_quote(r[3]) or (own(k) and quote.Quoter.has_verdict(r[3])))
                                                       for k, r in enumerate(self.resolved)):
            self._quote()
        return self.errors

    def _set_main(self):
        """a main of the class Cls(C) that contains a symbol is printed as its set term (docs/spec Definition 13.3): for a class C that is not a
        number class its value is the code of this term"""
        C = self.checker
        c = C.norm(C.sigs['main'][0]) if C.sigs.get('main') else None
        if c is None or c[:2] != ('K', 'Dset') or not C.datum(c[2][0]): return
        is_main = lambda r: r is not None and r[0] == 'def' and r[1] == 'main' and not r[2]
        if not any(is_main(r) and C.symbolic(r[3], {}) for r in self.resolved): return
        coded = K(CODED, c[2][0])
        self.resolved = [('def', 'main', [], ('app', ('var', CODED), [r[3]])) if is_main(r) else
                         ('decl', 'main', coded) if r is not None and r[:2] == ('decl', 'main') else r for r in self.resolved]
        C.sigs['main'] = [coded]

    def _specified_main(self, duties):
        """main demands the specifications of the definitions that it uses"""
        if not duties: return
        bodies, seen, todo = {r[1]: r[3] for r in self.resolved if r is not None and r[0] == 'def'}, set(), ['main']
        while todo:
            n = todo.pop()
            if n in bodies and n not in seen: todo += quote.names_in(bodies[n], set())
            seen.add(n)
        for i, r in enumerate(self.resolved):
            if r is not None and r[0] == 'def' and r[1] == 'main' and not r[2]:
                body = r[3]
                for d, text, name in duties:
                    if d in seen: body = ('app', ('var', 'specᴷ'), [('str', text), ('app', ('var', 'truthⱽ'), [('var', name)]), body])
                self.resolved[i] = ('def', 'main', [], body)

    def _statement_main(self):
        """a main of the class Verdict that contains a symbol or a quantifier has the class Prop (docs/spec Definition 13.3)"""
        self._set_main()
        C, omega = self.checker, K('Ω')
        if not C.sigs.get('main') or C.norm(C.sigs['main'][0]) != K('Verdict'): return
        for i, r in enumerate(self.resolved):
            if r is not None and r[0] == 'def' and r[1] == 'main' and not r[2] and applied_to(r[3], 'truthⱽ') is not None and C.is_open(applied_to(r[3], 'truthⱽ')):
                self.resolved[i] = ('def', 'main', [], applied_to(r[3], 'truthⱽ'))
                self.resolved = [('decl', 'main', omega) if x is not None and x[:2] == ('decl', 'main') else x for x in self.resolved]
                C.sigs['main'] = [omega]
                return

    def _install(self):
        """the system of the  @system  line: a constant of the class System or FormalSystem, of the program or of the library"""
        if not self.system: return
        C, (file, name) = self.checker, self.system
        c = next((st[2] for f, st, t in self.statements if not t and st[0] == 'decl' and st[1] == name), None)
        if c is None:
            name = (C.overloads.get(name) or [name])[0]
            c = C.sigs[name][0] if C.sigs.get(name) else None
        if c is None: raise ClassError(f"undeclared symbol {self.system[1]}")
        if c not in (K('System'), K('FormalSystem')): raise ClassError(f"{self.system[1]} has the class {syntax.show_type(c)}, not System or FormalSystem")
        C.install(name, c == K('FormalSystem')); self.system = (file, name)

    def register(self):
        """a system is registered before the program runs: what is wrong with it is a static error (docs/spec Proposition 10.17(ii))"""
        if self.system:
            try: self.val(self.system[1])
            except Refused as e: self.errors.append((*self.system, str(e)))

    def _ground_main(self, collect):
        """main is evaluated, so its value may not need that of a free parameter (docs/spec, Definition 13.3): a main about one is a statement"""
        C = self.checker
        if not C.taint.get('main') or C.sigs['main'][0][:2] == ('K', CODED): return      # (a set term is printed as it stands)
        body = next(r for (f, st, t), r in zip(self.statements, self.resolved) if not t and r[0] == 'def' and r[1] == 'main')
        seen, todo = set(), [(body[3], frozenset(body[2]))]
        defs = {r[1]: r for (f, st, t), r in zip(self.statements, self.resolved) if not t and r[0] == 'def'}
        found = None
        while todo and found is None:                    # the first free parameter that its value needs
            t, bound = todo.pop(0)
            if t[0] == 'var' and t[1] not in bound and t[1] not in seen:
                seen.add(t[1])
                if t[1] in C.free: found = t[1]
                elif C.taint.get(t[1]): todo.append((defs[t[1]][3], frozenset(defs[t[1]][2])))
            elif t[0] == 'app': todo += [(x, bound) for x in [t[1]] + t[2]]
            elif t[0] == 'lam': todo.append((t[2], bound | {p[0] for p in t[1]}))
        fname = next(f for f, st, t in self.statements if not t and st[0] == 'def' and st[1] == 'main')
        e = (f"its value needs the free parameter {self.hum_name(found)}, which has no value: a main about a free parameter is a "
             f"statement (class Prop), not a {syntax.show_type(C.sigs['main'][0])}")
        if not collect: raise ClassError(f"{os.path.basename(fname)}: main: {e}")
        self.errors.append((fname, 'main', e))

    def _free(self):
        """before checking: what the program defines, which of its names are free parameters (defined by sym, of a class other than
        Param), which it declares and never defines, and a first estimate of which definitions need the value of a free parameter
        (refined after checking: Checker.settle_taint)"""
        C = self.checker
        defined = {st[1] for f, st, t in self.statements if st[0] == 'def'}
        classes, C.free, C.program, C.undefined, C.taint = {}, {}, {}, set(), {}
        for f, st, trusted in self.statements:
            if st[0] != 'decl' or trusted: continue
            classes.setdefault(st[1], st[2])
            if st[1] not in defined and chain(st[2])[1] not in (K('𝒦'), K('𝒮')): C.undefined.add(st[1])
        user = [(st[1], st[2], st[3]) for f, st, t in self.statements if st[0] == 'def' and not t]
        for n, ps, body in user:
            C.program[n] = (classes.get(n), C.program.get(n, (None, 0))[1] + 1)
        for n, c in classes.items():                     # in declaration order
            if any(m == n and applied_to(b, 'sym') is not None for m, _, b in user) and c != PARAM: C.free[n] = None
        for f, st, t in self.statements:                 # (the definition of a library name counts: the program's is then its second)
            if t and st[0] == 'def' and st[1] in C.program: C.program[st[1]] = (C.program[st[1]][0], C.program[st[1]][1] + 1)
        C.program = {n: v for n, v in C.program.items() if v[0] is not None}
        def refs(t, bound, out):
            tag = t[0]
            if tag == 'var':
                if t[1] not in bound: out.update(C.overloads.get(t[1], [t[1]]))
            elif tag == 'app':
                refs(t[1], bound, out)
                for a in t[2]: refs(a, bound, out)
            elif tag == 'lam': refs(t[2], bound | {p[0] for p in t[1]}, out)
            elif tag == 'asc':
                if applied_to(t[1], 'sym') is not None and t[2] != PARAM: out.add(SYMBOL)
                refs(t[1], bound, out)
            elif tag == 'embed': refs(t[2], bound | {n for n, _ in t[1]}, out)
            return out
        uses = {n: refs(b, frozenset(ps), set()) for n, ps, b in user if n not in C.free}
        tainted, changed = set(C.free) | {SYMBOL}, True
        while changed:
            changed = False
            for n, u in uses.items():
                if n not in tainted and u & tainted: tainted.add(n); changed = True
        C.raw_taint = tainted - set(C.free)

    def _codes(self):
        """program-local codes (doc 1 format) for the program's own symbols, assigned when the program is checked and in a fixed
        order — the free parameters first, in declaration order (solutions list them so), then the other symbols in declaration order.
        Codes of statements name symbols by these numbers, so a re-spelled program (translate --to spec) names them as the
        original did; a bin program brings its codes in its local table."""
        order = list(self.checker.free)
        order += [st[1] for f, st, t in self.statements if not t and st[0] == 'decl' and st[1] != quote.ENV and st[1] in self.checker.sigs]
        for n in order: self.doc1.code(n, True)
        for r in self.resolved:
            if r is not None and r[0] == 'def' and r[1] == quote.ENV: self._rows(r[3])

    def _rows(self, t):
        """the names of the functions in the table of a translated program: a row (code, nat_gd … f …) is that of f at one class"""
        while t[0] == 'app' and t[1] == ('var', '∷'):
            code, row = t[2][0][2]; t = t[2][1]
            if row[0] != 'app' or row[1] != ('var', 'nat_gd'): continue
            f, b = row[2][2], f'.{code[2][0][1]}.'
            classes = [c for _, c in f[1]] if f[0] == 'lam' else []
            if f[0] == 'lam': f = f[2][1]
            name = self.doc1.b2s.get(b)
            if name is None: name = f'{f[1]}‹{len(self.doc1.local)}›'; self.doc1.s2b[name] = b; self.doc1.b2s[b] = name; self.doc1.local[name] = b
            if classes: self.checker.taken[name] = classes

    def hum_name(self, spec):
        """the human name of a spec symbol (reverse doc 2; a symbol of the program is its own name, x‹D› is x, and z₁ is z1)"""
        return self.human.get(spec) or self.checker.digits.get(spec) or base_name(spec)

    def _quote(self):
        """replace every statement φ by  simplify′ ε⌜⌝ ⌜φ⌝  and add the table of definitions (pymo/quote.py)"""
        Q = quote.Quoter(self)
        for k, r in enumerate(self.resolved):
            if r is None or r[0] != 'def': continue
            body = r[3] if self.statements[k][2] else Q.at_closed_arguments(r[2], r[3])
            if quote.Quoter.has_quote(body) or (not self.statements[k][2] and quote.Quoter.has_verdict(body)):
                classes = chain(self.checker.sigs[r[1]][0])[0] if len(self.checker.sigs[r[1]]) == 1 else []
                self.resolved[k] = ('def', r[1], r[2], Q.replace(body, {**dict.fromkeys(r[2], BOTTOM), **dict(zip(r[2], classes))}))
        tab = Q.table()
        self.checker.declare(quote.ENV, ('K', '𝔏', (('K', '𝔓', (('K', '𝔇', ()), ('K', '𝔔', ()))),)))
        # the table holds only numbers (codes), so it can stand before the program's own statements: a re-spelled program
        # (translate --to bin) then declares it before its first use
        at = next((k for k, (f, st, trusted) in enumerate(self.statements) if not trusted), len(self.statements))
        for k, st in enumerate((('decl', quote.ENV, ('K', '𝔏', (('K', '𝔓', (('K', '𝔇', ()), ('K', '𝔔', ()))),))), ('def', quote.ENV, [], tab))):
            self.statements.insert(at + k, (QUOTE, st, False)); self.resolved.insert(at + k, st)

    def build(self, steps=None, dominate=False):
        """link the evaluator.  steps: the step bound of the run;  dominate: evaluate all arguments of strict operations (imo_core.dominated)"""
        free, one, defs, seen = self.checker.free, set(), [], set()
        for (f, st, trusted), r in zip(self.statements, self.resolved):
            if r is None or r[0] != 'def' or r[1] in free or r[1] in seen: continue
            seen.add(r[1])
            defs.append((r[1], lambda r=r: syntax.erase_def(r[1], r[2], r[3])[1]))
            if trusted and os.path.basename(f) in PRIMITIVE_MODULES: one.add(r[1])
        M = self.machine = imo_core.Machine(defs, one, steps, dominate)
        for n in free:                                           # a free parameter has no value: forcing it is an error
            def boom(h=self.hum_name(n)):
                raise DemandError(f"{h} is a free parameter, so it has no value; use it in a statement — a relation such as "
                                  f"{h} == 1 — which is simplified, not evaluated")
            M.G[n] = Th(boom)
        if 'unknown' in seen:                                    # the primitive  unknown  (lib/param.imo): the end of the run
            def unknown(s): raise PlaceholderError(f"{imo_core.text_of(M, s.force())} unknown")
            M.override('unknown', 1, unknown)
        return M

    def set_index(self, n):
        """the index of the approximation that the printers of the library use (indexᴷ of lib/struct.imo)"""
        if 'indexᴷ' in self.checker.sigs: self.machine.G['indexᴷ'] = self.machine.term(imo_core.num_ast(syntax.int_numeral_text(n)))

    def val(self, name): return self.machine.val(name)

    # -- re-spelling of the checked, user-level (non-prelude) statements
    def user_statements(self):
        return [r for (f, s, t), r in zip(self.statements, self.resolved) if not t]

    def spelled(self):
        """the statements of the program as they are written in the spec and the binary notation, where a name has no digits: z1 is z₁"""
        sts, names = self.user_statements(), set()
        for s in sts:
            if s[0] == 'decl': names.add(s[1])
            elif s[0] == 'def': names |= set(s[2]) | binders(s[3])
        m = {n: undigit(n) for n in names if undigit(n) != n}
        self.doc1.rename(m)
        return [rename_statement(s, m) for s in sts]

    def spec_text(self):
        return ''.join(syntax.pp_statement(s) + '\n' for s in self.spelled())

    def bin_text(self):
        return layers.spec_statements_to_bin_text(self.spelled(), self.doc1, allow_new=True)

    def local_table(self):
        return self.doc1.render(names=self.doc1.local, header=["program-local symbols (same format as doc 1)"])

def load(files, trusted=PRELUDE, collect=False, prelude=True, steps=None, dominate=False):
    p = Program()
    if prelude:
        for f in PRELUDE: p.add_file(f, trusted=True)
    for f in files: p.add_file(f, trusted=(f in trusted))
    p.check(collect=collect)
    if not p.errors: p.build(steps, dominate)
    return p
