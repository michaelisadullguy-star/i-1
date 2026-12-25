"""
output.py -- printing values: the output side of the three notations, and the `main` entry point.

A value is printed as a NORMAL-FORM TERM in the chosen notation, so that what is printed can be read back, in that notation, as a
term that denotes the same value.  Nothing is computed on the host:

  * the normal forms are computed IN THE LANGUAGE:  ⊜ (canonical z/m) for spec and bin numbers, showq / showc (decimal text,
    reduced real and imaginary parts) for human numbers, decimals for the approximations shown next to stream elements;
  * the host walks the value as its declared class describes it (a list cell by cell, a pair as two parts, a tree node by node),
    reads digit strings (a digit is ⊤ or ⊥) and spells them, and turns code points into characters — the isomorphism
    "digit string ↔ Gaussian integer" (base_b.val) is the only arithmetic it ever does, and only to name a character.

`main` is evaluated and printed in one of four output notations (docs/spec Definition 7.9):
  * text        the text itself, written as it is, for a main of a class of texts, 𝕊 or 𝕮;
  * bin         the code of the value;
  * spec, hum   the value, as a normal-form term, and a newline.

Statements (class Prop, spec Ω — docs/predicates.md): a value of Ω is the CODE of a statement in simplest form (computed in the
language by simplify′).  The host spells the code in the human notation (Speller: reverse doc 2, infix with precedences, numbers by
the language's showc); for spec and bin output that text is read again — in the program's context, free parameters declared — by the
human reader and the class checker, and the resulting spec term is printed (bin: re-spelled by doc 1), so every printed statement
reads back.  A Bool that is undetermined (⍰, e.g. decide of a statement that is neither true nor false) is reported, not printed.

The output notation:  `--out bin|spec|hum|text`  on the command line, else an `@out …` line in the program, else text for a class of
texts, else the notation in which `main` is defined.
"""
import os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from imo_core import done, to_bool, to_list, stream_nth, char_code, Refused, Undefined, Halted, CONS_TH, NIL_TH, PAIR_TH
from base_b import val, numeral, to_digits
from classes import ENUM, QUANTIFY, CODED, K, chain, has_var, ClassError, DemandError, PlaceholderError, base_name, binder_name
from syntax import show_type, pp_term, erase, is_static, NO_CHAR
from imo import rename
import hum

MODES = ('bin', 'spec', 'hum', 'text')
ENDS = (DemandError, Refused, Undefined, Halted)              # what ends a run, whoever demanded the value
NUM = K('ℚ[i]')
PROP = K('Ω')

class PrintError(Exception): pass

UNDETERMINED = ("undetermined: this truth value is neither proved nor refuted — a statement that depends on its free parameters, or a "
                "relation on ℝ[i] that no rule decides (declare it Prop to print its simplest form instead of a Bool)")

def cell(v):
    """take a list / string cell apart; ⍰ (an undetermined Boolean inside the text) is reported, never printed as text"""
    r = v(CONS_TH)(NIL_TH)
    if not isinstance(r, tuple): raise PrintError(UNDETERMINED)
    return r

def boolean(v):
    r = v(done('T'))(done('F'))
    if r == 'T': return True
    if r == 'F': return False
    raise PrintError(UNDETERMINED)

def esc(s, q):
    return s.replace('\\', '\\\\').replace(q, '\\' + q).replace('\n', '\\n').replace('\t', '\\t')

class Printer:
    def __init__(self, P, mode, n=10):
        assert mode in MODES, mode
        self.P, self.mode, self.n = P, mode, n
        self.M = P.machine; self.C = P.checker

    # ---------------------------------------------------------------- helpers that call the language
    def call(self, f, *args):
        v = self.M.val(f)
        for a in args: v = v(done(a))
        return v

    def text_of(self, v):
        """a 𝕊 value -> python str (code point by code point)"""
        out, r = [], cell(v)
        while r[0] == 'C':
            out.append(self.char(r[1].force())); r = cell(r[2].force())
        return ''.join(out)

    def char(self, v):
        """a 𝕮 value -> python character"""
        k = char_code(self.M, v)
        return '\ufffd' if k is None or k == NO_CHAR or 0xD800 <= k <= 0xDFFF else chr(k)

    def char_out(self, v):
        """a character of a text that is written as UTF-8: a surrogate has no encoding (docs/spec Definition 7.9)"""
        k = char_code(self.M, v)
        if k == NO_CHAR: return ''
        if k is not None and 0xD800 <= k <= 0xDFFF: raise PrintError(f"the code point U+{k:04X} is a surrogate: it has no UTF-8 encoding, so this text cannot be written")
        return '\ufffd' if k is None else chr(k)

    def char_lit(self, q, v):
        """a character inside a literal; a surrogate is written \\u{D800}"""
        k = char_code(self.M, v)
        if k is not None and 0xD800 <= k <= 0xDFFF: return f'\\u{{{k:X}}}'
        return '' if k == NO_CHAR else '\ufffd' if k is None else esc(chr(k), q)

    def string_lit(self, v):
        out, r = [], cell(v)
        while r[0] == 'C': out.append(self.char_lit('"', r[1].force())); r = cell(r[2].force())
        return '"' + ''.join(out) + '"'

    def field(self, f, cls, *args):
        """a field of the record of a class (lib/class.imo: enᴷ, prᴷ, …), applied to arguments"""
        try: rec = self.C.record(cls)
        except ClassError as e: raise PrintError(str(e)) from None
        v = self.M.term(erase(('app', ('var', f), [rec]))).force()
        for a in args: v = v(done(a))
        return v

    def code(self, v, raw):
        """the code of a value (docs/spec Definition 7.9, mode bin); of a stream, the code of the element n"""
        cls = self.C.norm(raw)
        if cls[0] == 'K' and cls[1] == '𝔖': return self.code(stream_nth(v, self.n), cls[2][0])
        return self.digits(self.field('enᴷ', cls, v))

    def pair(self, v):
        a, b = v(PAIR_TH)
        return a.force(), b.force()

    def digits(self, v): return numeral(to_list(v))          # a digit string, most significant digit first ('0' for zero)

    # ---------------------------------------------------------------- spelling, by class
    def is_(self, cls, name):
        return self.C.leq(cls, K(name)) and self.C.leq(K(name), cls)

    def term(self, v, cls):
        """the normal-form term of v (of class cls) in spec or hum notation (bin is spelled from spec)"""
        C, hum = self.C, self.mode == 'hum'
        raw = cls
        cls = C.norm(cls)
        if cls[0] != 'K': raise PrintError(f"cannot print a value whose class is not known ({show_type(raw)})")
        head, args = cls[1], cls[2]
        if head == 'Rel': return self.term(v, args[0])           # the same value, relative to the assumptions of a formal system
        if cls == PROP: return self.statement(v, PROP)
        if head in ('Cls', CODED): return self.statement(v, K('Cls', args[0]))           # a set is the code of its set term
        if cls == K('Param'):                                    # a formal name prints as the identifier it spells (bin has only the term)
            s = self.text_of(v); return f'(sym "{esc(s, chr(34))}")' if self.mode == 'bin' else s
        if self.is_(raw, '𝕊') or (head == '𝔏' and args and C.norm(args[0]) == K('𝕮')):
            return self.string_lit(v)
        if C.leq(raw, K('𝕮')):
            return "'" + self.char_lit("'", v) + "'"
        if C.leq(raw, NUM) and cls != K('Code'): return self.number(v, raw)      # (a raw code prints as itself, docs/spec Definition 6.5: its record below)
        if head == '𝔹': return ('true' if boolean(v) else 'false') if hum else ('⊤' if boolean(v) else '⊥')
        if head == '𝔒':
            k = v(done(0))(done(1))(done(2))
            return (['less', 'same', 'greater'] if hum else ['⋖', '≖', '⋗'])[k]
        if head == '𝔏':
            el, items, r = args[0], [], cell(v)
            if C.norm(el) == K('𝔹') and not hum:                 # a digit string 𝔇 = 𝔏 𝔹 is a Gaussian integer: (◀ numeral)
                return f"(◀ {self.digits(v)})"
            while r[0] == 'C':
                items.append(self.term(r[1].force(), el)); r = cell(r[2].force())
            if hum: return '[' + ', '.join(items) + ']'
            out = '⊘'
            for x in reversed(items): out = f'(∷ {x} {out})'
            return out
        if head == '𝔓':
            a, b = self.pair(v)
            x, y = self.term(a, args[0]), self.term(b, args[1])
            return f'pair({x}, {y})' if hum else f'(⊗ {x} {y})'
        if head == '𝔗':
            tag, body = self.pair(v)
            if to_bool(tag):
                a, b = self.pair(body)
                x, y = self.term(a, cls), self.term(b, cls)
                return f'node({x}, {y})' if hum else f'(❁ {x} {y})'
            x = self.term(body, args[0])
            return f'leaf({x})' if hum else f'(❀ {x})'
        if head == '𝔖':
            return self.term(stream_nth(v, self.n), args[0])
        if head in ('→', '𝔄'):
            raise PrintError(f"a value of class {show_type(raw)} has no normal form to print (it is a function)")
        if not hum and has_set(cls): return self.reread(self.spelled(self.text_of(self.field('prᴷ', cls, self.M.val('⊤'), v))), {}, {}, cls)      # a set keeps the human text of its condition
        return self.spelled(self.text_of(self.field('prᴷ', cls, self.M.val('⊤' if hum else '⊥'), v)))      # every other class prints as its record says

    def spelled(self, text):
        """the text of a value, or of a failure, with the statements in it: lib/struct.imo writes the code of each between two marks"""
        from imo_core import list_value
        def one(m): return self.statement(self.field('deᴷ', PROP, list_value(self.M, [int(d) for d in reversed(m[1])])), None)
        return re.sub('\ue0f0([01]*)\ue0f1', one, text)

    # ---------------------------------------------------------------- statements (class Ω)
    def statement(self, v, cls=PROP):
        """a statement or a set (its code) in the output notation: hum text; spec / bin: that text read again and checked"""
        if self.mode == 'hum': return self.neutral(Speller(self).spell(v), cls)
        local = {}                                               # x‹D› is spelled by a name of its own, so that it reads back as itself
        sp = Speller(self, local)
        return self.reread(self.neutral(sp.spell(v), cls), local, sp.renamed, cls)

    def neutral(self, text, cls):
        """the text of a statement; the verdict `undetermined` is a value and not a statement"""
        if cls == PROP and text == 'undetermined': raise PrintError(NO_STATEMENT)
        return text

    def reread(self, text, local, renamed, want):
        """the spec term of a human statement, read in the program's context (free parameters declared; local: symbol x‹D› -> its name in text;
        renamed: the symbol that the name of a set-builder in the text is read as -> its symbol): the checker chooses ≐ or ≐ᴿ,
        inserts ⇡ and prop, and marks statements — the marks are dropped, the term is what a reader of the output reads back"""
        P, C = self.P, self.C
        try:
            ts = hum.lex_hum(text)
            term, j = P.hum.expr(ts, 0, 0, set(local.values()))
            if j != len(ts): raise SyntaxError(f"unexpected {ts[j]}")
            term = C.elaborate(term, {a: n for n, a in local.items()})
        except (SyntaxError, AssertionError, IndexError) as e:
            raise PrintError(f"the statement {text!r} cannot be read in the human notation ({e})")
        saved, C.local_names = C.local_names, set()
        try:
            cls, t = C.synth(term, {}, want if want is not None and has_set(want) else None)
            fitted = t if want is None else C.fit(t, cls, want)
        except ClassError as e:
            raise PrintError(f"the statement {text!r} does not read back in this program: {e}")
        finally:
            C.local_names = saved
        if fitted is None: raise PrintError(f"{text!r} reads back as a {show_type(cls)}, not as a {'statement' if want == PROP else show_type(want)}")
        return pp_term(rename(strip_quotes(fitted), renamed))

    def number(self, v, cls):
        if self.mode == 'hum':
            f = 'showq' if self.C.leq(cls, K('ℚ')) else 'showc'
            return self.text_of(self.call(f, v))
        z, m = self.pair(self.call('⊜', v))
        zt, mt = self.digits(z), self.digits(m)
        return zt if mt == '1' else f'(÷ {zt} {mt})'

    def comment(self, v, cls):
        """the remark printed after a stream element (none in bin: the binary notation has no comments)"""
        cls = self.C.norm(cls)
        if self.mode == 'bin' or not (cls[0] == 'K' and cls[1] == '𝔖'): return ''
        mark = '--' if self.mode == 'hum' else '⍝'
        el = cls[2][0]
        approx = ''
        if self.C.leq(el, NUM):
            x = stream_nth(v, self.n)
            re = self.text_of(self.call('decimals', self.call('ℜ', x), self.lit(12)))
            im = self.call('ℑ', x)
            if not to_bool(self.call('≐', im, self.lit(0))):
                imt = self.text_of(self.call('decimals', im, self.lit(12)))
                approx = f', ≈ {re} {"-" if imt.startswith("-") else "+"} {imt.lstrip("-")} i'
            else:
                approx = f', ≈ {re}'
        return f'   {mark} element {self.n} of the stream{approx}'

    def lit(self, k):
        """the language value of a small natural number, built from its digits (the reader's numeral expansion)"""
        from base_b import to_digits
        from imo_core import list_value
        return self.call('⊗', list_value(self.M, to_digits((k, 0))), list_value(self.M, [1]))

    def show(self, v, cls):
        return self.code(v, cls) if self.mode == 'bin' else self.term(v, cls) + self.comment(v, cls)

NO_STATEMENT = "undetermined: this verdict is neither proved nor refuted, and it has no simplest form that could be printed as a statement (declare it Verdict to print it)"

def has_set(c):
    """does the class c contain a class of definition sets?"""
    return c[0] == 'K' and (c[1] in ('Dset', 'Sets') or any(map(has_set, c[2])))

def strip_quotes(t):
    """a checked term without the statement marks of the class checker"""
    if t[0] == 'quote': return strip_quotes(t[1])
    if t[0] == 'app': return ('app', strip_quotes(t[1]), [strip_quotes(a) for a in t[2]])
    if t[0] == 'lam': return ('lam', t[1], strip_quotes(t[2]))
    return t

# the five constructors of a code (lib/prove.imo):  (code cn cs ca cl cv)
CODE_CB = (done(lambda x: ('n', x)), done(lambda c: ('s', c)), done(lambda f: (lambda a: ('a', f, a))),
           done(lambda b: ('l', b)), done(lambda k: ('v', k)))
FORMULA_ARGS = {'∧', '∨', '¬', '⇒', '⇔', '∧Ω', '∨Ω', '¬Ω', '⇒Ω', '⇔Ω', 'prop', 'decide', 'code_rd'}   # their operands are statements
TRANSPARENT = {'⇡', 'prop', 'decide', 'code_rd'}                       # embeddings: spelled as their argument
TIGHT = {'*', '/', '^'}                                                  # infix operators written without spaces
ASSOC = {'+', '*'}                                                       # right operand not parenthesised at equal precedence

HOLE = lambda i: chr(0xE000 + i)                                 # stands for the bound name of the i-th open set-builder in a text that is not finished
WORD = re.compile('[A-Za-z0-9_\x80-\ud7ff\ue100-\U0010ffff]+')

class Speller:
    """the human spelling of the code of a statement (docs/predicates.md §5; the rules are fixed — the engine's tests use them):
         ⊤ true, ⊥ false, ∨ or (2), ∧ and (3; an ∧ directly inside an ∨ is parenthesised), ¬ not (prefix 4), relations == != lt leq
         gt geq (4), + - (6, left), * / (7, left), prefix - (8), ^ (9, right; its base is parenthesised unless atomic), √ ∗ ℜ ℑ as
         sqrt conj re im, root(p, k) with p a coefficient list, any other symbol by its human name (reverse doc 2), free
         parameters and symbols of the program by their own names (x‹D› as x).  An operand is parenthesised when its precedence is lower than required
         (the right operand of - and / also when it is equal).  A number (𝔮ⁿ q) is spelled by the language's showc; its
         precedence: a non-negative real integer 10, a negative real integer 8, a real fraction 7, a pure imaginary 7, both parts 6."""
    def __init__(self, printer, local=None):
        self.pr = printer; self.P = printer.P
        self.local = local                                       # to be read again: symbol x‹D› -> a name that nothing else has
        self.open, self.renamed = [], {}                         # the symbols of the set-builders around; the symbol of {y in D | …} in the text read again -> its symbol
        self.rev = {}
        for e in self.P.doc2.entries:
            if e['role'] in ('value', 'infixl', 'infixr', 'infix', 'prefix'):
                for x in e['rhs']: self.rev.setdefault(x, e)

    def spell(self, v): return self.go(v, True)[0]

    @staticmethod
    def node(v):
        cn, cs, ca, cl, cv = CODE_CB
        try: r = v(cn)(cs)(ca)(cl)(cv)
        except (*ENDS, Refused): raise
        except Exception: r = None
        if not isinstance(r, tuple): raise PrintError(NO_STATEMENT)
        return r

    def symbol(self, c):
        """the spec name of a symbol code (a digit string: the doc 1 code, or a program-local code)"""
        b = '.' + numeral(to_digits(val(to_list(c)))) + '.'
        name = self.P.doc1.b2s.get(b)
        if name is None: raise PrintError(f"a statement mentions the symbol code {b}, which neither doc 1 nor this program names")
        return name

    def go(self, v, formula):
        """-> (text, precedence, kind) of the code v; formula: a statement position (else a term position)"""
        n = self.node(v)
        if n[0] == 'n':
            x = n[1].force()
            if formula:
                r = x(done('T'))(done('F'))
                if r not in ('T', 'F'): raise PrintError(UNDETERMINED)
                return ('true' if r == 'T' else 'false'), 10, 'atom'
            return self.number(x)
        if n[0] == 's': return self.app(self.symbol(n[1].force()), [], formula)
        if n[0] == 'a':
            args = []
            while n[0] == 'a':
                args.append(n[2].force()); n = self.node(n[1].force())
            if n[0] != 's': raise PrintError("a statement applies something that is not a symbol (a λ): it has no human spelling")
            return self.app(self.symbol(n[1].force()), args[::-1], formula)
        if n[0] == 'v':
            k = val(to_list(n[1].force()))[0]
            if 1 <= k <= len(self.open): return HOLE(len(self.open) - k), 10, 'atom'      # the name a set-builder binds: chosen by builder
        raise PrintError("a statement contains a λ or a bound variable: it has no human spelling yet")

    def function(self, v, c):
        """a function x |-> e of class c, or (domain text, the open name, value text) of one with one argument; None when v is no λ or its class is not known"""
        c = c and self.P.checker.norm(c); n = self.written(v)
        if n[0] != 'l' or not c or c[0] != 'K' or c[1] != '→' or has_var(c[2][0]): return None
        a, r = c[2]; hole = HOLE(len(self.open)); r = self.P.checker.norm(r)
        self.open.append(None)
        try:
            inner = self.function(n[1].force(), r)
            text = f'{inner[1]} in {inner[0]} |-> {inner[2]}' if inner else self.go(n[1].force(), r in (PROP, K("𝔹"), K("Verdict")))[0]
        finally: self.open.pop()
        words, names = set(WORD.findall(text)), ('x', 'y', 'z', 'u', 'v', 'w')
        x = next((y for y in names if y not in words and y not in self.P.checker.sigs), None)
        k = 1
        while x is None:
            k += 1
            if not set(str(k)) & {'0', '1'} and f'x_{k}' not in words and f'x_{k}' not in self.P.checker.sigs: x = f'x_{k}'
        return self.hum_class(a), x, text.replace(hole, x)

    def argument(self, v, c, formula):
        """an argument of a function: a λ is written with the class of its variable"""
        f = self.function(v, c)
        return self.go(v, formula)[0] if f is None else f'{f[1]} in {f[0]} |-> {f[2]}'

    def builder(self, args):
        """{ x in D | φ }: the bound name is x, or x_2, x_3, … (a name that nothing else in φ has) when φ mentions another x"""
        n, b = self.node(args[0]), self.node(args[1])
        if n[0] != 's' or b[0] != 'l': raise PrintError("a set-builder without a symbol")
        s = self.symbol(n[1].force()); D = self.P.checker.sigs[s][0]; hole = HOLE(len(self.open))
        self.open.append(s)
        try: phi = self.go(b[1].force(), True)[0]
        finally: self.open.pop()
        if self.local is not None and any(o == s and HOLE(i) in phi for i, o in enumerate(self.open)):
            raise PrintError(f"a set-builder about {base_name(s)} mentions the {base_name(s)} of the one around it: it has no spec term")
        words, x, k = set(WORD.findall(phi)), base_name(s), 1
        while x in words:
            k += 1
            while set(str(k)) & {'0', '1'} or f'{base_name(s)}_{k}' in self.P.checker.sigs: k += 1
            x = f'{base_name(s)}_{k}'
        self.renamed[binder_name(x, D)] = s
        return f"{{{x} in {self.hum_class(D)} | {phi.replace(hole, x)}}}"

    def hum_class(self, c):
        """the human spelling of a class (reverse doc 2; the last name when there are several: \\CC, not \\R)"""
        if not c[2] and is_static(c[1]): return str(val([int(d) for d in reversed(c[1])])[0])
        name = next((e['hum'] for e in reversed(self.P.doc2.entries) if e['role'] == 'class' and e['rhs'] == [c[1]]), c[1])
        return name + ('(' + ', '.join(map(self.hum_class, c[2])) + ')' if c[2] else '')

    def number(self, q):
        try: t = self.pr.text_of(self.pr.call('showc', q))
        except (*ENDS, PrintError): raise
        except Exception: raise PrintError("a statement holds a value that is not a number where a number is expected") from None
        if ' + ' in t or ' - ' in t: p = 6
        elif t.endswith('i') or '/' in t: p = 7
        elif t.startswith('-'): p = 8
        else: p = 10
        return t, p, 'num'

    def own(self, name):
        """the text of a symbol of the program: its name, or for x‹D› the name x — when the text is read again, a fresh one"""
        if self.local is None: return self.P.hum_name(name)
        x = base_name(name)
        if x == name: return x
        if name not in self.local:
            k = len(self.local)
            while f'{x}_{k}' in self.P.checker.sigs or f'{x}_{k}' in self.local.values(): k += 1
            self.local[name] = f'{x}_{k}'
        return self.local[name]

    @staticmethod
    def par(x, need, avoid=()):
        return f'({x[0]})' if x[1] < need or x[2] in avoid else x[0]

    def app(self, name, args, formula):
        if name == 'datum' and len(args) == 2:                   # a literal: the record of its class prints the value
            r, x = self.node(args[0]), self.node(args[1])
            if r[0] != 'n' or x[0] != 'n': raise PrintError("a literal of a statement without its class")
            M = self.pr.M
            return self.pr.text_of(self.pr.call('pr_gd', r[1].force(), M.val('⊤'), x[1].force())), 10, 'atom'
        if name in ('known', 'named') and len(args) == 2: return self.go(args[1], formula)
        classes = self.P.checker.taken.get(name, [])
        if name in self.P.checker.free: classes = chain(self.P.checker.sigs[name][0])[0]
        if name not in self.P.checker.free: name = base_name(name)      # the name of a function at one class, h‹C›, is h
        r = self.P.checker.records_of(name, len(args))                  # the records in front of its arguments are not written
        args, classes = args[r:], classes[r:]
        k = len(args)
        if name in ('⊤', '⊥') and k == 0: return ('true' if name == '⊤' else 'false'), 10, 'atom'
        if name in TRANSPARENT and k == 1: return self.go(args[0], formula and name != '⇡')
        if name == '⊘' and k == 0: return '[]', 10, 'atom'
        if name == '∷' and k == 2:                               # a list code:  [a, b, …]
            items, rest = [self.go(args[0], False)[0]], args[1]
            while True:
                n = self.node(rest)
                if n[0] == 's' and self.symbol(n[1].force()) == '⊘': break
                if n[0] == 'a':
                    h = self.node(n[1].force())
                    if h[0] == 'a':
                        hh = self.node(h[1].force())
                        if hh[0] == 's' and self.symbol(hh[1].force()) == '∷':
                            items.append(self.go(h[2].force(), False)[0]); rest = n[2].force(); continue
                raise PrintError("a list code that does not end in ⊘")
            return '[' + ', '.join(items) + ']', 10, 'atom'
        if name in QUANTIFY and k == 2:
            t = self.builder(args)[1:-1].replace(' | ', ' . ', 1)          # {x in D | φ}
            return ('forall ' if name == '∀Ω' else 'exists ') + t, 0, 'quantifier'
        if name == 'setb' and k == 2: return self.builder(args), 10, 'atom'
        if name in ENUM and k == 1:
            t = self.go(args[0], False)[0]
            if t[:1] == '[': return '{' + t[1:-1] + '}', 10, 'atom'
        sub = name in FORMULA_ARGS
        if name in ('∨', '∨Ω') and k == 2:
            a, b = self.go(args[0], True), self.go(args[1], True)
            return f"{self.par(a, 3, ('and',))} or {self.par(b, 2, ('and',))}", 2, 'or'
        if name in ('∧', '∧Ω') and k == 2:
            a, b = self.go(args[0], True), self.go(args[1], True)
            return f"{self.par(a, 4)} and {self.par(b, 3)}", 3, 'and'
        if name in ('¬', '¬Ω') and k == 1:
            return 'not ' + self.par(self.go(args[0], True), 4), 4, 'not'
        e = self.rev.get(name)
        h = e['hum'] if e else self.own(name)
        role = e['role'] if e else 'value'
        if role in ('infixl', 'infixr', 'infix') and k == 2:
            P_ = e['prec']
            a, b = self.go(args[0], sub), self.go(args[1], sub)
            if h == '^': ln, rn = 10, P_                                  # the base of ^ is parenthesised unless atomic
            elif role == 'infixl': ln, rn = P_, (P_ if h in ASSOC else P_ + 1)
            elif role == 'infixr': ln, rn = P_ + 1, P_
            else: ln, rn = P_ + 1, P_ + 1
            sep = h if h in TIGHT else f' {h} '
            return f"{self.par(a, ln)}{sep}{self.par(b, rn)}", P_, 'op'
        if role == 'prefix' and k == 1:
            P_ = e['prec']
            a = self.go(args[0], sub)
            x = self.par(a, P_)
            if h == '-' and x.startswith('-'): x = f'({a[0]})'         # never "--" (the human notation's comment mark)
            return (f'{h} {x}' if h[:1].isalpha() else f'{h}{x}'), P_, 'op'
        if k == 0 and role == 'value': return h, 10, 'atom'
        if h in ('forall', 'exists') and k in (2, 3) and classes:      # a quantifier, without or with a budget
            f, d = self.function(args[0], classes[0]), self.set_text(args[1])
            if f: return f"{h} {f[1]} in {d or f[0]}{f' within {self.go(args[2], False)[0]}' if k == 3 else ''} . {f[2]}", 0, 'quantifier'
        if role != 'value': raise PrintError(f"{h} applied to {k} argument(s) has no human spelling")
        return h + '(' + ', '.join(self.argument(a, c, sub) for a, c in zip(args, classes + [None] * k)) + ')', 10, 'atom'

    def written(self, v):
        """the node of a code; of a known value with its term, (known S t), the node of the term t"""
        n = self.node(v)
        if n[0] == 'a':
            f = self.node(n[1].force())
            if f[0] == 'a' and (g := self.node(f[1].force()))[0] == 's' and self.symbol(g[1].force()) == 'known': n = self.node(n[2].force())
        return n

    def set_text(self, v):
        """the set of a quantifier, None for a whole class"""
        n = self.written(v)
        return None if n[0] == 's' and self.symbol(n[1].force()) == 'everyᴷ' else self.go(v, False)[0]

# -------------------------------------------------------------------- main
def output_mode(P, override=None, name='main'):
    if override: return override
    if P.out_mode: return P.out_mode
    if P.checker.sigs.get(name) and P.checker.is_text(P.checker.sigs[name][0]): return 'text'
    return P.notation_of.get(name, 'spec')

def run_main(P, mode=None, n=None, write=None):
    """evaluate `main` and write its output; returns the output notation used.  A free parameter whose value is needed is reported
    (PrintError), as an undetermined truth value is; a placeholder that is demanded ends the run (PlaceholderError)."""
    try: return _run_main(P, mode, n, write)
    except Refused as e:
        if '\ue0f0' not in str(e): raise
        raise Refused(Printer(P, 'hum', 10 if n is None else n).spelled(str(e))) from None
    except PlaceholderError: raise
    except DemandError as e: raise PrintError(str(e)) from None

def _run_main(P, mode=None, n=None, write=None):
    write = write or (lambda s: (sys.stdout.write(s), sys.stdout.flush()))
    if 'main' not in P.checker.sigs:
        raise PrintError("this program has no main:  define  main ∶ <class>  (spec),  main in <Class> := …  (hum)")
    mode = output_mode(P, mode)
    cls = P.checker.sigs['main'][0]
    C = P.checker
    P.set_index(10 if n is None else n)
    if mode == 'text' and not (C.leq(cls, K('𝕮')) or C.leq(cls, K('𝕊'))):
        raise PrintError(f"--out text prints a text; main is of class {show_type(cls)}, which is not a class of texts")
    v = P.val('main')
    pr = Printer(P, mode, 10 if n is None else n)
    if mode == 'text':                                      # the text itself, as UTF-8 (the classes of texts: String and Char)
        if C.leq(cls, K('𝕮')): write(pr.char_out(v)); return mode
        r = cell(v)
        while r[0] == 'C':                                  # stream the text: an infinite String prints as long as it lasts
            write(pr.char_out(r[1].force())); r = cell(r[2].force())
        return mode
    write(pr.show(v, cls) + '\n')
    return mode
