"""
quote.py -- the compiler side of statements (docs/predicates.md, docs/prove.md).  A statement — a relation on ℝ[i], a relation or
predicate about a free parameter, a connective with a statement operand (pymo/classes.py marks them ('quote', φ, …)) — is simplified
from DEFINITIONS whenever it is evaluated or output, so its checked term φ is replaced by a term that builds φ's CODE at run time:

    numeral / closed number or Boolean                     (𝔮ⁿ value)       — decided directly (a subset of ℚ[i] or 𝔹)
    symbol                                                (𝔮ˢ code)        — its doc 1 code (a numeral; a local code for the program's own symbols)
    free parameter x (x ≔ (sym "x"), or x‹D›)             (𝔮ˢ code of x)   — program-local codes, numbered in DECLARATION order
    (unknown "x")                                         itself          — taking the code apart demands it: the run ends with  x unknown
    application, λ, bound variable                        (𝔮ᵃ f a) (𝔮ˡ b) (𝔮ᵛ k)   — de Bruijn indices
    a variable bound outside φ, not a number              (𝔮ᵛ k) with k beyond φ's binders: any value, the same for every use
    a variable bound outside φ, of class Ω or Cls D       its value (a statement or a set IS its code)
    prop b, decide φ, ∧Ω ∨Ω ¬Ω ⇒Ω ⇔Ω                       transparent: the code of b or φ, and the plain connectives ∧ ∨ ¬ ⇒ ⇔
    a closed value of a class of codes (a string, …)      (dt_gd R value)  — a literal: the code of the value and the record R of its class
    any other closed value (a function, a record)         (kn_gd value c)  — with the code c of its term, for the output
    a function that lib/prove.imo does not know           (𝔮ˢ code) with an evaluator in the table (lib/ground.imo): its value at closed arguments

and the statement becomes  (simplify′ ε⌜⌝ ⌜φ⌝) — its simplest form, computed in the language by simplify′ (lib/solve.imo) — where  ε⌜⌝  is one table,
for the whole program, of (code, ⌜definition⌝) for the program's symbols that the codes mention (transitively), for the prelude
functions that are defined by series (exp, sin, cos, sinh, cosh, log, atan), and (code of x, ⌜𝔲 k⌝) for every free parameter x that is
mentioned, k its domain (0 ℂ, 1 ℝ, 2 ℚ(i), 3 ℚ, 4 ℤ[i], 5 ℤ, 6 ℕ, 7 𝔹, 8 another class, with its record).  Nothing is decided here: this is a
spelling of terms as numbers, like the reader's expansion of numerals.
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from classes import (undigit, K, V, A, BOTTOM, ClassError, REL_R, CONN_O, SETS, SET_RELATIONS, QUANTIFY, CODED, PROP, chain, mk_chain, has_var, has_name, implicit,
                      is_binder)
from syntax import show_type, is_static
from base_b import to_digits, numeral

UNFOLD = ['exp', 'sin', 'cos', 'sinh', 'cosh', 'log', 'atan']
ENV = 'ε⌜⌝'
NUM, BOOL, VERDICT, CHAR = K('ℚ[i]'), K('𝔹'), K('Verdict'), K('𝕮')
# the views of a statement that need the domains of its parameters: they get the table of definitions in front of the code of the statement
VIEWS = {'verdict_pair': 'pair_dc', 'verdict_pair_at': 'pairn_dc', 'rewrite': 'rule_sy', 'rewrite_if': 'rulc_sy', 'rewrite_equation': 'rule_eq_sy',
         'axiom': 'axiom_sy', 'grounded_system': 'gsys_sy'}
# the same under the system that the program installs (lib/system.imo): they get the system in front of the table
UNDER = {'simplify′': 'simplify_under', 'set′': 'set_under', 'pair_dc': 'pair_sy', 'pairn_dc': 'pairn_sy'}
# the equalities and the disequalities of the classes of codes, with the number of records in front of their two operands
EQUAL = {'≐ˢ': (0, True), '=param': (0, True), 'eqz2': (0, True), '≐ⱽ': (1, True), '⩶': (1, True), '≠ⱽ': (1, False), '≠ʳ': (1, False), '≐ᴮ': (0, True), '≠ᴮ': (0, False)}
# the set terms of lib/finset.imo and the operations of lib/sets.imo that they are written with
SET_OPS = {'∪ᴰ': (0, '∪ᶜ'), '∩ᴰ': (0, '∩ᶜ'), '∖ᴰ': (0, '∖ᶜ'), '∁ᴰ': (0, '∁ᶜ'), '∪ˢ': (0, '∪ᶜ'), '∩ˢ': (1, '∩ᶜ'), '∖ˢ': (1, '∖ᶜ'),
           'set_enum': (1, None), 'cls_enum': (1, None), 'cls_finite': (1, None), 'cls_dset': (1, None), 'dset_finite': (1, None)}
LABELS = {'label_set', 'label_dset', 'label_in'}          # a value with the set that it is said to be in
DOMAINS = {'dom_set', 'dom_dset', 'dom_in'}               # the value of a function at an argument that has to be in a set
TRANSPARENT = {'prop', 'decide', 'code_rd', 'propⱽ', 'asⱽ', 'truthⱽ', 'decideⱽ', 'vd'}      # 𝔹 ↔ Ω: a truth value or a statement inside a statement is written as itself
SET_REL = {'⊆ˢ': (1, '⊆ᶜ'), '⊆ᴰ': (1, '⊆ᶜ'), '≐ᴰ': (1, '≐ᶜ'), '≠ᴰ': (1, '≠ᶜ')}      # the relations of finite sets and definition sets, their records, that of set terms
CONN_V = {'∧ⱽ': '∧', '∨ⱽ': '∨', '¬ⱽ': '¬', '⇒ⱽ': '⇒', '⇔ⱽ': '⇔'}      # the connectives of verdicts -> those of statements
CONDITIONALS = ('⋔', '⋔ⱽ', '⋔Ω')
CONNECTIVES = set(CONN_V) | set(CONN_V.values()) | set(CONN_O)      # their operands are statements
EVALUATED = {'propⱽ', 'refineᶜ', '∀ᴸ', '∃ᴸ'}              # the statements that a verdict makes
FAITHFUL = {'𝕮', '𝔏', '𝔓', 'Zmod', 'Set', 'Param', 'ℤ²', 'ℕ²', '𝔒', 'ℕ', 'ℤ', 'ℚ', 'ℤ[i]', 'ℚ[i]', '𝔹', 'Verdict'}
WRITTEN = {'𝔮ⁿ', 'tb_gd', 'dt_gd', '▶', '𝔮ᵛ'}
MAX_INLINE = 20000

def digits(text): return A('↓ᶻ', ('num', text))      # the digit string of a numeral (well-classed: ↓ᶻ ∶ ℚ[i] → 𝔇)
def count(k): return ('num', numeral(to_digits((k, 0))))
def nat(k): return digits(numeral(to_digits((k, 0))))
def cons(xs):
    out = V('⊘')
    for x in reversed(xs): out = A('∷', x, out)
    return out

def not_known(c):
    """is a part of the class c open (the elements of an empty list)?  Such a class cannot be written"""
    return c[0] != 'K' or any(map(not_known, c[2]))

def chain_of(t):
    """the elements of a list that is written out: ∷ x (∷ y ⊘)"""
    out = []
    while t[0] == 'app' and t[1] == V('∷') and len(t[2]) == 2: out.append(t[2][0]); t = t[2][1]
    return out if t == V('⊘') else None

def is_pair(t): return t[0] == 'app' and t[1] == V('⊗')
def mentions_class(c, name): return c[0] == 'K' and (c[1] == name or any(mentions_class(a, name) for a in c[2]))
def nodes(t):
    if t[0] == 'app': return 1 + nodes(t[1]) + sum(map(nodes, t[2]))
    if t[0] in ('lam', 'embed'): return 1 + nodes(t[2])
    return 1 + nodes(t[1]) if t[0] in ('asc', 'quote') else 1

def names_in(t, out):
    if t[0] == 'var': out.add(t[1])
    elif t[0] == 'app':
        names_in(t[1], out)
        for a in t[2]: names_in(a, out)
    elif t[0] in ('lam', 'embed'): names_in(t[2], out)
    elif t[0] in ('asc', 'quote'): names_in(t[1], out)
    return out

def with_values(t, env):
    """t with the values of the variables that are bound around it, env: name -> closed term, or None when the value is not known"""
    tag = t[0]
    if tag == 'var': return env.get(t[1]) or t
    if tag == 'app': return ('app', with_values(t[1], env), [with_values(a, env) for a in t[2]])
    if tag == 'lam': return ('lam', t[1], with_values(t[2], {**env, **{p[0]: None for p in t[1]}}))
    if tag == 'quote': return ('quote', with_values(t[1], env), {n: c for n, c in t[2].items() if env.get(n) is None})
    return t

def open_in(t, env):
    """does the term mention a variable that is bound around it?"""
    tag = t[0]
    if tag == 'var': return t[1] in env
    if tag == 'app': return open_in(t[1], env) or any(open_in(a, env) for a in t[2])
    if tag == 'lam': return open_in(t[2], {n: v for n, v in env.items() if all(n != p[0] for p in t[1])})
    return tag == 'quote' and open_in(t[1], env)

def around(t):
    """the variables around the statement in  truthⱽ φ"""
    return around(t[2][0]) if t[0] == 'app' and t[2] else t[2] if t[0] == 'quote' else {}

def names_reals(C, t):
    """is there a statement with a variable of class ℝ or ℂ that is bound outside?"""
    if t[0] == 'quote': return any((k := C.domain(c)) is not None and k <= 1 for c in t[2].values()) or names_reals(C, t[1])
    if t[0] == 'app': return names_reals(C, t[1]) or any(names_reals(C, a) for a in t[2])
    return t[0] == 'lam' and names_reals(C, t[2])

class Quoter:
    def __init__(self, program):
        self.P = program; self.C = program.checker
        self.defs = {}                     # program symbol -> (params, body, declared class)
        self.prelude = {}                  # prelude symbol -> (params, body)
        self.needed = []                   # symbols whose definitions go into the table, in order
        self.natives = {}                  # the evaluators: symbol (name or name‹class›) -> (function, the readers of its arguments, the writer of its result)
        self.made = 0                      # how many statements of other statements have a number
        for (f, st, trusted), r in zip(program.statements, program.resolved):
            if r is None or r[0] != 'def': continue
            if r[1] in self.C.free: continue
            if trusted:
                if r[1] in UNFOLD: self.prelude[r[1]] = (r[2], r[3])
            else:
                self.defs[r[1]] = (r[2], r[3], self.C.sigs[r[1]][0])
        self.free = dict(self.C.free)
        for n in self.free: self.P.doc1.code(n, True)       # program-local codes in declaration order (solutions list them so)
        self.stmt = {n for n, (ps, b, c) in self.defs.items() if self.has_quote(b)}   # definitions that contain a statement
        about = {n for n, (ps, b, c) in self.defs.items() if names_reals(self.C, b)}
        self.named = bool(about)           # does a statement of the program mention a variable of class ℝ or ℂ?
        uses = {n: names_in(b, set()) & set(self.defs) for n, (ps, b, c) in self.defs.items()}      # what each function of the program uses, directly or not
        while True:
            more = {n: u.union(*(uses[m] for m in u)) for n, u in uses.items()}
            done = all(len(more[n]) == len(uses[n]) for n in uses); uses = more
            if done: break
        self.exact = {n for n, u in uses.items() if n not in u and (n in about or u & about)}      # the functions, none of them recursive, that make a statement about a real or complex argument

    def code(self, name):
        b = self.P.doc1.code(CONN_O.get(name) or CONN_V.get(name, name), True)
        return digits(b[1:-1])

    def symbol(self, name): return A('𝔮ˢ', self.code(name))

    def need(self, name):
        if (name in self.defs or name in self.prelude or name in self.natives or name in self.free) and name not in self.needed: self.needed.append(name)

    def placeholder(self, n):
        """𝔮ᵘ "l"  when the value of the name n of the program is the placeholder  unknown "l"  or this placeholder applied to arguments, else None"""
        seen = set()
        while n in self.defs and not self.defs[n][0] and n not in seen:
            seen.add(n); t = self.defs[n][1]
            while t[0] == 'app' and t[1] != V('unknown'): t = t[1]
            if t[0] == 'app': return A('𝔮ᵘ', *t[2])
            if t[0] != 'var': break
            n = t[1]
        return None

    # -- classes of sub-terms, to decide what is a value
    def is_value_class(self, c):
        if c is None: return False
        c = self.C.norm(c)
        if c[0] != 'K': return False
        return c == BOOL or self.C.leq(c, NUM)

    @staticmethod
    def has_quote(t):
        if t[0] == 'quote' or (t[0] == 'var' and (t[1] in VIEWS or t[1] in ('setbᴰ', CODED))): return True
        if t[0] == 'app': return Quoter.has_quote(t[1]) or any(Quoter.has_quote(a) for a in t[2])
        if t[0] == 'lam': return Quoter.has_quote(t[2])
        return False

    def has_rel(self, t):
        """must t be written as a code (not evaluated): does it contain a statement, a relation on ℝ[i], or a symbol whose
        definition contains a statement?"""
        if t[0] == 'quote': return True
        if t[0] == 'var': return t[1] in REL_R or t[1] in CONN_O or t[1] in self.stmt
        if t[0] == 'app': return self.has_rel(t[1]) or any(self.has_rel(a) for a in t[2])
        if t[0] == 'lam': return self.has_rel(t[2])
        return False

    @staticmethod
    def free_in(t, names):
        if t[0] == 'var': return t[1] in names
        if t[0] == 'app': return Quoter.free_in(t[1], names) or any(Quoter.free_in(a, names) for a in t[2])
        if t[0] == 'lam':
            inner = names - {p[0] for p in t[1]}
            return Quoter.free_in(t[2], inner)
        if t[0] == 'quote': return Quoter.free_in(t[1], names)
        return False

    def is_set_term(self, t):
        """is the quoted term t a set (class Cls D), not a statement?"""
        f = t[1][1] if t[0] == 'app' and t[1][0] == 'var' else None
        if f in SETS: return f not in SET_RELATIONS
        return f in self.defs and self.C.is_set(chain(self.defs[f][2])[1])

    @staticmethod
    def scope(ib, outer): return {**outer, **{n: c if c is not None else BOTTOM for n, c in ib}}

    def closed(self, t, ib, outer):
        """has t no parameter and no variable of the binders inside the statement?"""
        names = {n for n, _ in ib}
        return not self.has_rel(t) and not self.free_in(t, names) and not self.C.mentions(t, frozenset(names | set(outer)))

    # -- the code of a term.  ib: binders inside the quote (innermost last) with their classes;  outer: classes of variables bound outside
    def q(self, t, ib, outer, typed=True):
        tag = t[0]
        if tag == 'quote': return self.formula(t[1], ib, outer, typed)
        if tag in ('chr', 'str') and typed: return A('dt_gd', V('charᴷ' if tag == 'chr' else 'strᴷ'), t)
        if tag in ('num', 'chr', 'str'): return A('𝔮ⁿ', t)
        names = [n for n, _ in ib]
        if tag == 'var':
            n = t[1]
            if n in names: return A('𝔮ᵛ', nat(len(names) - max(i for i, m in enumerate(names) if m == n)))
            if n in outer:
                c = outer[n]
                leaf = self.leaf(t, c)
                if leaf is not None: return leaf
                if self.C.is_prop(c) or self.C.is_set(c): return self.foreign(A('code_rd', t), n)      # a statement or a set: its value is its code
                k = self.C.domain(c)
                if k is not None and k <= 1: return A('nm_gd', t, self.symbol(n))      # a real or complex argument is known by its name only
                return A('𝔮ᵛ', nat(len(names) + 1 + list(outer).index(n)))
            if n in self.free:
                self.need(n); return self.symbol(n)
            if typed and n == '𝐔': return A('dt_gd', V('verdictᴷ'), t)
            if typed and n not in self.defs and n in self.C.sigs and all(self.is_value_class(c) for c in self.C.sigs[n]):
                return self.number(t, self.C.sigs[n][0])
            if n in self.defs and n not in self.stmt and not self.C.needs_free(n):
                leaf = self.leaf(t, self.defs[n][2])
                if leaf is not None: return leaf
            hole = self.placeholder(n)
            if hole is not None: return hole                      # it stands in the statement, not in the table: another statement does not demand it
            self.need(n)
            return self.symbol(n)
        if tag == 'app':
            f, args = t[1], t[2]
            if f == V('unknown'): return A('𝔮ᵘ', *t[2])     # a placeholder: no code, so whoever reads it demands it
            h = f[1] if f[0] == 'var' else None
            if (h == 'setb' or h in QUANTIFY) and len(args) == 2 and args[0][0] == 'var' and args[0][1] in self.free and args[0][1] not in names:
                s = args[0][1]; self.need(s)                      # (setb x φ) binds x: the code of φ is a λ-code
                body = self.formula(args[1], ib + [(s, self.C.sigs[s][0])], outer, typed)
                return A('𝔮ᵃ', A('𝔮ᵃ', self.q(f, ib, outer, typed), self.symbol(s)), A('𝔮ˡ', body))
            if typed:
                if (h in EVALUATED and not self.free_in(t, set(names))
                        and not self.C.mentions(t, frozenset(outer))):       # found by evaluation, without a symbol: evaluated in front of the statement around it
                    if h == 'propⱽ': return self.foreign(self.written(args[0], outer))
                    return self.foreign(A('code_rd', self.replace(t)))
                here = h is not None and h not in names and h not in outer
                if h in TRANSPARENT and here and len(args) == 1: return self.q(args[0], ib, outer, typed)
                if self.closed(t, ib, outer):
                    leaf = self.leaf(t, self.C.class_of(t, self.scope(ib, outer)))
                    if leaf is not None: return leaf
                if here:
                    done = self.special(h, args, ib, outer)
                    if done is not None: return done
                    s = self.native(h, t, len(args), self.scope(ib, outer))
                    if s is not None:
                        out = self.symbol(s)
                        for a in args: out = A('𝔮ᵃ', out, self.argument(a, ib, outer))
                        return out
            out = self.q(f, ib, outer, typed)
            part = self.formula if typed and h in CONNECTIVES and h not in names and h not in outer else self.q
            for a in args: out = A('𝔮ᵃ', out, part(a, ib, outer, typed))
            return out
        if tag == 'lam':
            out = self.q(t[2], ib + list(t[1]), outer, typed)
            for _ in t[1]: out = A('𝔮ˡ', out)
            return out
        raise ClassError(f"a statement cannot be written as a code: {tag}")

    def formula(self, t, ib, outer, typed=True):
        """the code of t in the place of a statement: a symbol of the class Verdict says there that it is true (vs_gd of lib/ground.imo does the same after a
        function is unfolded)"""
        s = t
        while s[0] == 'app' and s[1][0] == 'var' and s[1][1] in TRANSPARENT and len(s[2]) == 1: s = s[2][0]
        if typed and s[0] == 'app' and s[1][0] == 'var' and s[1][1] in CONDITIONALS and len(s[2]) == 3:
            return A('apps', A('𝔮ˢ', V('ᶜ⋔')), cons([self.formula(a, ib, outer) for a in s[2]]))
        if s == V('𝐔'): self.need('𝐔'); return self.symbol('𝐔')
        return self.equal(VERDICT, s, V('𝐓'), ib, outer) if typed and self.free_verdict(s, ib, outer) else self.q(t, ib, outer, typed)

    def free_verdict(self, t, ib, outer):
        """a symbol of the class Verdict"""
        if t[0] != 'var' or t[1] not in self.free: return False
        c = next((c for m, c in reversed(ib) if m == t[1]), None) or (None if t[1] in outer else self.C.sigs[t[1]][0])
        return c is not None and self.C.norm(c) == VERDICT

    # -- a function at closed arguments
    def at_closed_arguments(self, params, body):
        """a definition of the program in which every call of a function at closed arguments has the body of the function, whose statements are about
        the terms of the arguments and not about their names: a relation of two reals that is decided from the terms need not be from the names"""
        if not self.exact: return body
        self.grown = nodes(body)
        return self.inlined(body, {p: None for p in params})

    def inlined(self, t, env):
        tag = t[0]
        if tag == 'app':
            f, args = t[1], t[2]
            h = f[1] if f[0] == 'var' and f[1] not in env else None
            if h in self.exact and h in self.defs:
                ps, b, _ = self.defs[h]
                vals = [with_values(a, env) for a in args]
                vals = [None if open_in(v, env) else v for v in vals]
                grown = self.grown + nodes(b) + sum(nodes(v) for v in vals if v is not None)
                if len(args) >= len(ps) and any(v is not None for v in vals[:len(ps)]) and grown <= MAX_INLINE:
                    self.grown = grown
                    classes = [None if has_var(c) else c for c in chain(self.defs[h][2])[0]] + [None] * len(ps)
                    fun = ('lam', list(zip(ps, classes)), self.inlined(b, dict(zip(ps, vals))))
                    return ('app', fun, [self.inlined(a, env) for a in args])
            if h in ('label_in', 'dom_in') and len(args) >= 5:       # the guard at the term of the argument
                v, out = with_values(args[4], env), [self.inlined(a, env) for a in args]
                if args[2][0] == 'lam' and not open_in(v, env):
                    loc = {n: c for n, c in around(args[2][2]).items() if env.get(n) is None}
                    out[2] = ('lam', args[2][1], A('truthⱽ', ('quote', A('∈ᶜ', v, with_values(args[3], env)), loc)))
                return ('app', f, out)
            return ('app', self.inlined(f, env), [self.inlined(a, env) for a in args])
        if tag == 'lam': return ('lam', t[1], self.inlined(t[2], {**env, **{p[0]: None for p in t[1]}}))
        return with_values(t, env) if tag == 'quote' else t

    def foreign(self, code, source=None):
        """the code of a statement that is made elsewhere: the named numbers in it are not those of this statement"""
        if not self.named: return code
        if source is not None: key = self.symbol(source)
        else: self.made += 1; key = A('𝔮ⁿ', count(self.made))
        return A('cq_gd', key, code)

    # -- leaves: the closed terms that are evaluated
    def number(self, t, c):
        """a closed term of a number class or of 𝔹 as a leaf"""
        return A('tb_gd' if self.C.norm(c) == BOOL else '𝔮ⁿ', t)

    def leaf(self, t, c):
        """a closed term of class c as a leaf of a statement: a number, a truth value, a literal, or a list or pair of such; None for any other class"""
        if c is None: return None
        if self.is_value_class(c) and self.C.norm(c) != CHAR: return self.number(t, c)
        if chain_of(t) is not None or is_pair(t): return None            # written out: its parts are leaves
        w = None if self.C.norm(c) == VERDICT else self.writer(c)
        return None if w is None else A('▶', ('app', w, [t]))

    def writer(self, c):
        """the function that writes a value of class c as the code of a term (lib/ground.imo): (⊤, code), or (⊥, _) for an undetermined verdict"""
        c = self.C.norm(c)
        if c == BOOL: return V('wb_gd')
        k = self.C.domain(c)
        if k is not None and k > 1: return V('wn_gd')
        if c[0] != 'K': return None
        n, a = c[1], c[2]
        if n == 'Verdict': return V('wv_gd')
        if n == '𝔏' and a[0] != CHAR:
            w = self.writer(a[0]); return None if w is None else A('wl_gd', w)
        if n == '𝔓':
            x, y = self.writer(a[0]), self.writer(a[1])
            return None if x is None or y is None else A('wp_gd', x, y)
        return A('wd_gd', self.C.record(c)) if self.C.datum(c) else None

    def reader(self, c):
        """the function that reads an argument of class c from the code of a closed term (lib/ground.imo); None for rv_gd, which reads numbers, truth values,
        literals, known values, and lists and pairs of them"""
        c = self.C.norm(c)
        if c[0] != 'K': return None
        n, a = c[1], c[2]
        if n == 'Verdict': return V('rw_gd')
        if n == 'Ω': return V('rs_gd')
        if n == '→': return A('rf_gd', (None if has_var(a[0]) else self.writer(a[0])) or V('wk_gd'), self.reader(a[1]) or V('rv_gd'))
        if n == '𝔏':
            r = self.reader(a[0]); return None if r is None else A('rl_gd', r)
        if n == '𝔓':
            x, y = self.reader(a[0]), self.reader(a[1])
            return None if x is None and y is None else A('rp_gd', x or V('rv_gd'), y or V('rv_gd'))
        return None

    def native(self, h, t, n, loc):
        """the symbol that the application t = (h …) of a function with an evaluator is written with: h, or h‹C› when the class C of its value or a class
        that says how an argument is read is not the same at every use.  None for a function that lib/prove.imo knows, and for one whose value is no number, truth value, verdict or literal"""
        C = self.C
        if h not in C.sigs or n == 0 or h in self.free or h in self.stmt: return None
        if 'ᶜ' + h in C.sigs or h in CONN_V or h in CONN_O or h in self.prelude: return None
        if h in self.defs and C.needs_free(h): return None
        c, ps = None, []
        if len(C.sigs[h]) == 1:
            ps, r = chain(C.sigs[h][0])
            if len(ps) >= n and not has_var(mk_chain(ps[n:], r)): c = mk_chain(ps[n:], r)
        s = h
        if c is None:
            c = C.class_of(t, loc)
            if c is None or has_var(c): return None
            s = f'{h}‹{show_type(C.norm(c))}›'
        w = self.writer(c)
        if w is None: return None
        if len(ps) >= n and not any(map(has_var, ps[:n])): classes = ps[:n]
        else: classes = [C.class_of(a, loc) for a in t[2]]
        readers = [k and self.reader(k) for k in classes]
        if len(ps) < n or any(map(has_var, ps[:n])):
            if any(readers): s = h + '‹' + ' → '.join([show_type(C.norm(k)) if r else '_' for k, r in zip(classes, readers)] + [show_type(C.norm(c))]) + '›'
        if s not in self.natives:
            self.natives[s] = (h, [r or V('rv_gd') for r in readers], w)
            C.taken[s] = classes
        self.need(s)
        return s

    def argument(self, a, ib, outer):
        """an argument of a function with an evaluator: a closed one that is no number and no literal is a known value with the code of its term"""
        closed = self.closed(a, ib, outer)
        try: code = self.q(a, ib, outer)
        except ClassError:
            if not closed: raise
            code = A('𝔮ˢ', V('ᶜknown'))
        written = code[0] == 'app' and code[1][0] == 'var' and code[1][1] in WRITTEN
        return code if written or not closed or chain_of(a) is not None or is_pair(a) else A('kn_gd', a, code)

    # -- the terms whose code is not the application of a symbol: equalities in a class of codes, memberships, conditionals, labels
    def special(self, h, args, ib, outer):
        C, loc = self.C, self.scope(ib, outer)
        no = lambda e, positive: e if positive or e is None else A('un_sv', V('ᶜ¬'), e)
        if h in EQUAL and len(args) == EQUAL[h][0] + 2:
            k, positive = EQUAL[h]; a, b = args[k:]
            c = C.class_of(a, loc)
            if c is None or c == BOTTOM: c = C.class_of(b, loc)
            if k and args[0] == V('verdictᴷ'): c = VERDICT            # a statement and a verdict
            return None if c is None else no(self.equal(c, a, b, ib, outer), positive)
        characters = any(self.about_characters(a, ib, outer) for a in args)
        is_char = lambda a: (c := C.class_of(a, loc)) is not None and C.norm(c) == CHAR
        if h in ('≐', '≠') and len(args) == 2 and characters and all(map(is_char, args)):
            return no(self.equal(CHAR, args[0], args[1], ib, outer), h == '≐')
        if 'ᶜ' + h in C.sigs and characters and any(C.domain(p) is not None for e in C.sigs[h] for p in chain(e)[0]) and any(map(is_char, args)):
            out = self.symbol(h)                                  # a character among numbers is its number, ord(c)
            for a in args:
                q = self.q(a, ib, outer) if not is_char(a) else A('𝔮ⁿ', a) if self.closed(a, ib, outer) else self.q(A('ord', a), ib, outer)
                out = A('𝔮ᵃ', out, q)
            return out
        if (h == '∈ˢ' and len(args) == 3) or (h == '∈ᴰ' and len(args) == 2):
            s = self.set_code(args[-1], ib, outer)
            return None if s is None else A('bi_sv', V('ᶜ∈ᶜ'), self.q(args[-2], ib, outer), s)
        where = lambda holds, value: A('apps', A('𝔮ˢ', V('ᶜ⋔')), cons([holds, value, self.symbol('undefᴷ')]))
        if h in LABELS and len(args) >= 2:                        # a labelled value is the value when it is in the set, and else no value
            s = self.set_code(args[-2], ib, outer)
            if s is None: return None
            value = self.q(args[-1], ib, outer)
            return where(A('bi_sv', V('ᶜ∈ᶜ'), value, s), value)
        if h in SET_REL and len(args) == SET_REL[h][0] + 2:
            k, op = SET_REL[h]
            a, b = self.set_code(args[k], ib, outer), self.set_code(args[k + 1], ib, outer)
            return None if a is None or b is None else A('bi_sv', self.code(op), a, b)
        if h == 'setbᴰ' or (h in SET_OPS and SET_OPS[h][1] is None and len(args) == SET_OPS[h][0] + 1): return self.set_code(('app', V(h), args), ib, outer)
        if h in DOMAINS and len(args) >= 3:                       # the value of a function at an argument that is in its domain, and else no value
            s = self.set_code(args[-3], ib, outer)
            return None if s is None else where(A('bi_sv', V('ᶜ∈ᶜ'), self.q(args[-2], ib, outer), s), self.q(args[-1], ib, outer))
        if h in CONDITIONALS and len(args) >= 3: return A('apps', A('𝔮ˢ', V('ᶜ⋔')), cons([self.formula(args[0], ib, outer)] + [self.q(a, ib, outer) for a in args[1:]]))
        return None

    def about_characters(self, t, ib, outer):
        """does a character occur in the term?"""
        tag = t[0]
        if tag == 'chr': return True
        if tag == 'var':
            n = t[1]
            c = next((c for m, c in reversed(ib) if m == n), outer.get(n))
            if c is None: c = self.C.sigs.get(n, [None])[0]
            return c is not None and mentions_class(self.C.norm(c), '𝕮')
        if tag == 'app': return self.about_characters(t[1], ib, outer) or any(self.about_characters(a, ib, outer) for a in t[2])
        return tag in ('lam', 'quote') and self.about_characters(t[2 if tag == 'lam' else 1], ib, outer)

    def equal(self, c, a, b, ib, outer):
        """a == b in the class c, as the code of a statement; None when it is the application of the equality of the class to two open terms"""
        C = self.C
        c = C.norm(c)
        two = lambda op, x, y: A('bi_sv', op, x, y)
        if c == BOOL: return two(V('ᶜ⇔'), self.q(a, ib, outer), self.q(b, ib, outer))
        if C.domain(c) is not None: return two(V('ᶜ≐'), self.q(a, ib, outer), self.q(b, ib, outer))
        if c[0] == 'K' and c[1] in ('Set', 'Dset'):
            x = self.set_code(a, ib, outer)
            y = None if x is None else self.set_code(b, ib, outer)
            if y is not None: return two(self.code('≐ᶜ'), x, y)
        parts = None                                              # two lists, or two pairs, that are written out: part by part
        if c[0] == 'K' and c[1] == '𝔏':
            x, y = chain_of(a), chain_of(b)
            if x is not None and y is not None:
                if len(x) != len(y): return V('fl_sv')
                parts = [(c[2][0], p, r) for p, r in zip(x, y)]
        elif c[0] == 'K' and c[1] == '𝔓' and is_pair(a) and is_pair(b): parts = list(zip(c[2], a[2], b[2]))
        if parts is not None:
            every = [self.equal(d, x, y, ib, outer) for d, x, y in parts]
            return None if None in every else A('andl_sv', cons(every))
        if not C.datum(c): return None
        r, opened = C.record(c), lambda t: t[0] == 'quote' or not self.closed(t, ib, outer)
        if opened(a) and opened(b) and any(chain_of(t) is not None or is_pair(t) for t in (a, b)): return None
        x, y = (self.q(t, ib, outer) if opened(t) else A('dt_gd', r, t) for t in (a, b))
        self.natives.setdefault('≐ⱽ', ('≐ⱽ', [V('rv_gd')] * 3, V('wv_gd'))); self.need('≐ⱽ')
        opaque = self.symbol('≐ⱽ')
        return two(V('ᶜ≐'), x, y) if self.faithful(c) else A('eqc_gd', r, A('𝔮ˢ', V('ᶜ≐')), opaque, x, y)

    def faithful(self, c):
        """a class whose equality is known to be that of the codes; for any other class the record says it when the program runs"""
        c = self.C.norm(c)
        return c[0] == 'K' and c[1] in FAITHFUL and all((x[0] == 'K' and is_static(x[1])) or self.faithful(x) for x in c[2])

    def set_code(self, s, ib, outer):
        """the code of a set (a finite set, a definition set or a set over a number class) as a term of lib/sets.imo, whose elements the engine knows; None when
        the set is open and not written with these operations"""
        C, loc = self.C, self.scope(ib, outer)
        if s[0] == 'quote': return self.q(s[1], ib, outer)
        if s[0] == 'app' and s[1][0] == 'var':
            h, args = s[1][1], s[2]
            if h == 'setbᴰ' and len(args) == 6 and args[4][0] == 'var':
                x = args[4][1]; self.need(x)
                k = self.code(x)
                body = self.q(args[5], ib, outer)
                return A('bi_sv', V('ᶜsetb'), A('𝔮ˢ', k), A('cl_st', k, body))
            if h == 'to_set' and len(args) == 2 and chain_of(args[1]) is not None:
                return A('en₂_gd', cons([self.q(x, ib, outer) for x in chain_of(args[1])]))
            if h in SET_OPS and len(args) > SET_OPS[h][0]:
                k, op = SET_OPS[h]; parts = []
                for a in args[k:]:
                    parts.append(self.set_code(a, ib, outer))
                    if parts[-1] is None: return None
                if op is None: return parts[0]
                return A('un_sv', self.code(op), parts[0]) if len(parts) == 1 else A('bi_sv', self.code(op), *parts[:2])
        if s[0] == 'var' and s[1] not in loc and s[1] in self.defs:
            ps, body, _ = self.defs[s[1]]
            if not ps and (C.needs_free(s[1]) or (body[0] == 'app' and body[1] == V('setbᴰ'))): return self.set_code(body, [], {})
        c = C.class_of(s, loc)
        if c is None: return None
        c = C.norm(c)
        if C.set_elem(c) is not None: return self.q(s, ib, outer)
        if not self.closed(s, ib, outer) or c[0] != 'K': return None
        n, a = c[1], c[2]
        if n == '𝔏':
            w = self.writer(c); return None if w is None else A('un_sv', V('ᶜenum'), A('▶', ('app', w, [s])))
        if n not in ('Set', 'Dset'): return None
        try: r = C.record(a[0])
        except ClassError: return None
        if n == 'Set': return A('cls_enum' if C.domain(a[0]) is not None else 'es_gd', r, s)
        self.natives.setdefault('∈ᴰ', ('∈ᴰ', [V('rv_gd')] * 2, V('wv_gd'))); self.need('∈ᴰ')
        k = self.code('∈ᴰ')
        try: named = self.q(s, ib, outer)
        except ClassError: named = A('𝔮ˢ', V('ᶜknown'))
        body = A('bi_sv', k, A('𝔮ᵛ', nat(1)), A('kn_gd', s, named))
        return A('ds_gd', r, s, A('bi_sv', V('ᶜsetb'), A('𝔮ˢ', V('ᶜelt')), A('𝔮ˡ', body)))

    # -- the table of definitions
    def definition_code(self, name):
        if name in self.free:                              # a free parameter of domain k:  ⌜𝔲 k⌝, with the record of its class and the set of its domain
            k = self.free[name]
            out = A('𝔮ᵃ', self.symbol('𝔲'), A('𝔮ⁿ', count(k)))
            if k == 8:                                     # and the number of the values when it is known to be small
                c = self.C.sigs[name][0]
                try: r = self.C.record(c)
                except ClassError: r = V('∅ᴷ')
                out = A('𝔮ᵃ', out, A('𝔮ⁿ', A('⊗', r, count(self.C.size(c) or 0))))
            if name in self.C.guards:
                s = self.set_code(self.C.guards[name][1], [], {})
                if s is not None:
                    if k != 8: out = A('𝔮ᵃ', out, A('𝔮ⁿ', count(0)))
                    out = A('𝔮ᵃ', out, s)
            return out
        if name in self.natives:
            f, readers, w = self.natives[name]
            classes = self.C.taken.get(name, [])
            function = V(f)
            if any(c is not None and self.C.norm(c)[:2] == ('K', '→') for c in classes):      # it takes a function: with the classes of its arguments, which the printer needs
                ps = [('ξ' + undigit(str(i + 1)), None if c is None or not_known(c) else c) for i, c in enumerate(classes)]
                function = ('lam', ps, ('app', V(f), [V(x) for x, _ in ps]))
            return A('nat_gd', cons(readers), w, function, self.written_definition(f) if f in self.defs and not self.renames(f) else V('nx_gd'))
        return self.written_definition(name)

    def renames(self, f):
        """does f only give a value another class (from_C of a class declaration)?  A statement keeps its name"""
        return self.defs[f][1][0] == 'app' and self.defs[f][1][1] == V('asᴰ')

    def written_definition(self, name):
        """the code of the definition of a name of the program, or of one of the functions of lib/prove.imo that a proof unfolds"""
        if name in self.defs:
            params, body, c = self.defs[name]
            ps = []
            for p in params:
                c = self.C.norm(c)
                if c[0] == 'K' and len(c[2]) == 2: ps.append((p, c[2][0])); c = c[2][1]
                else: ps.append((p, None)); c = BOTTOM
            out = self.q(body, ps, {}, True)
        else:
            params, body = self.prelude[name]
            out = self.q(body, [(p, None) for p in params], {}, False)
        for _ in params: out = A('𝔮ˡ', out)
        return out

    def with_table(self, f, *args):
        """(f ε⌜⌝ …), or (f′ SYSTEM ε⌜⌝ …) when the program installs a system and f depends on it"""
        if self.C.system is not None and f in UNDER: return A(UNDER[f], V(self.C.system[0]), V(ENV), *args)
        return A(f, V(ENV), *args)

    def written(self, v, loc):
        """the statement that a verdict v without a symbol makes: true or false when it is decided, else the statement that is written (docs/spec
        Definition 13.4: a search whose budget does not decide it is a neutral term); a value, as `undetermined`, is no statement"""
        try: code = self.q(v, [], loc)
        except ClassError: code = None
        if code is None or code[1] == V('dt_gd'): return A('code_rd', A('propⱽ', self.replace(v, loc)))
        return A('writtenⱽ', self.replace(v, loc), code)

    def is_statement(self, t, loc):
        c = self.C.class_of(t, loc)
        return c is not None and self.C.is_prop(c)

    @staticmethod
    def has_verdict(t):
        """does the term contain a statement that a verdict makes?"""
        if t[0] == 'app': return t[1] in (V('propⱽ'), V('∀ᴸ'), V('∃ᴸ')) or Quoter.has_verdict(t[1]) or any(map(Quoter.has_verdict, t[2]))
        return t[0] == 'lam' and Quoter.has_verdict(t[2])

    def replace(self, t, loc={}):
        """every statement φ replaced by  simplify′ ε⌜⌝ ⌜φ⌝, every set S by  set′ ε⌜⌝ ⌜S⌝.  loc: the classes of the variables around t"""
        tag = t[0]
        if tag == 'quote': return self.with_table('set′' if self.is_set_term(t[1]) else 'simplify′', self.formula(t[1], [], t[2], True))
        if tag == 'var' and t[1] in VIEWS: return self.with_table(VIEWS[t[1]])
        if tag == 'app':                                   # a view of a statement reads the statement as it is written, not its normal form
            f, args = t[1], t[2]
            if f == V(CODED):                              # a set about a parameter is printed as its set term (docs/spec Definition 13.3)
                s = self.set_code(args[0], [], {})
                if s is None: raise ValueError("a set about a free parameter that is not written with set-builders, enumerations and their operations has no value to print")
                return self.with_table('set′', s)
            if f == V('setbᴰ') and len(args) == 6:         # { x in C | φ }: the finite set of the solutions when φ is solved, else the set of the guard
                guard = self.replace(args[3], loc)
                plain = A('built_setᴰ', args[1], args[2], guard)
                if args[4][0] != 'var' or args[5][0] != 'quote' or self.others(args[5][1], args[4][1]): return plain
                x = args[4][1]; self.need(x)
                try: phi = self.q(args[5][1], [], args[5][2])
                except ClassError: return plain
                return A('solved_setᴰ', *args[:3], guard, A('solved_gd', V(ENV), self.code(x), phi))
            if f == V('propⱽ') and not self.C.mentions(args[0], frozenset(loc)):
                s = self.written(args[0], loc)
                return s[2][0] if s[1] == V('code_rd') else self.with_table('simplify′', s)
            if f in (V('∀ᴸ'), V('∃ᴸ')): return self.with_table('simplify′', A('code_rd', ('app', f, [self.replace(a, loc) for a in args])))
            view = f[0] == 'var' and f[1] in VIEWS
            return ('app', self.replace(f, loc), [self.q(a[1], [], a[2], True) if view and a[0] == 'quote' else A('code_rd', self.replace(a, loc)) if view and self.is_statement(a, loc) else self.replace(a, loc)
                                                 for a in args])
        if tag == 'lam': return ('lam', t[1], self.replace(t[2], {**loc, **{n: c if c is not None else BOTTOM for n, c in t[1]}}))
        return t

    def others(self, t, x):
        """does the statement contain a parameter other than x?"""
        if t[0] == 'var': return t[1] != x and not is_binder(t[1]) and self.C.needs_free(t[1])
        if t[0] == 'app': return self.others(t[1], x) or any(self.others(a, x) for a in t[2])
        return t[0] in ('lam', 'quote') and self.others(t[2] if t[0] == 'lam' else t[1], x)

    def table(self):
        entries, k = [], 0
        while k < len(self.needed):                        # quoting a definition can need more definitions
            name = self.needed[k]; k += 1
            entries.append((name, A('⊗', self.code(name), self.definition_code(name))))
        # the free parameters come first, in DECLARATION order: that is the order in which solutions list them (a name that the library
        # also uses as a bound variable has a library code, so the order of the codes says nothing about the order of declaration; the names that
        # set-builders bind stand before them, so that {x in D | x + y == 3} is written so)
        first = [e for n, e in sorted((e for e in entries if e[0] in self.free), key=lambda e: (not is_binder(e[0]), list(self.free).index(e[0])))]
        return cons(first + [e for n, e in entries if n not in self.free])
