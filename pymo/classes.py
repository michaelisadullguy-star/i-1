"""
classes.py -- the class checker of i-1.

The language has no types.  A class is a SET OF MATHEMATICS together with a representation of its elements by codes: the fields ℂ, ℝ, ℚ(i), ℚ, the
rings ℤ[i] and ℤ, the naturals ℕ, and the sets that are built from them.  A declaration  x ∶ C  is the statement x ∈ C.  The checker proves the
memberships that follow from the declarations; a membership in a set that is given by a condition is checked at the value (docs/foundation.md).

Rules (all enforced here)
  * every symbol must be DECLARED  (name ∶ class)  before it is defined or used;
  * classes are terms:  atoms (ℕ ℤ ℚ ℝ ℤ[i] ℚ[i] ℝ[i] 𝔹 𝕮 𝕊 𝔻 …)  and constructors  (→ A B) (𝔏 A) (𝔖 A) (𝔗 A) (𝔄 A) (𝔓 A B);
  * a symbol may carry several declarations (overloads = an intersection of classes);
  * facts   (⊆ A B)  subclass,   (≣ A B)  class equation,   (↪ f)  f is a canonical (widening) coercion;
  * lambda binders must be annotated   (x ∶ A ↦ …);   definition parameters take their classes from the declaration;
  * numerals get the smallest class containing their value:  ℕ ⊆ ℤ ⊆ ℤ[i] ⊆ ℚ[i],  ℤ ⊆ ℚ ⊆ ℚ[i],  radix numerals are ℚ or ℚ[i];
  * 'trusted' files (the prelude) have their signatures recorded but their bodies are NOT checked.

Declarations of a program (docs/predicates.md §2; docs/spec §13.1)
  * every declaration needs a definition:  x ≔ (sym "x")  makes x a FREE PARAMETER, the symbol σ(x, class of x);  x ≔ (unknown "x")
    makes it a placeholder;  a declaration with no definition is an error;
  * the string is the literal of the declared name, else the error is  name mismatch;  a free parameter occupies its name, and a
    second definition of it, in either order, is the error  name occupied;
  * an embedded declaration  [{(sym "x") in D, …}] φ  and the ascription  ((sym "x") in D)  build the symbol σ(x, D), written x‹D› in
    the spec notation: over an occupied name D must lie in the registered class (a specification), over a defined one in its class;
  * the class of a free parameter must be one of the number classes ℕ ℤ ℚ ℤ[i] ℚ[i] ℝ ℝ[i] or a class below one of them (its domain is
    the smallest);  demanding its value is an error.

Statements (the class Prop, spec Ω — docs/predicates.md)
  * STATEMENTS have class Ω and are marked ('quote', φ, classes of the variables bound outside φ): pymo/quote.py writes φ as a
    code and the simplifier (lib/solve.imo, simplify′) computes its simplest form when it is evaluated.  They are
      - a relation on ℝ[i] (≐ᴿ ≺ᴿ …),
      - an application whose class is 𝔹 or Ω and one of whose arguments mentions a free parameter (outside quoted statements) — a
        relation about one (x == 1), a predicate of the program or of the prelude applied to one,
      - a connective on statements (∧Ω ∨Ω ¬Ω ⇒Ω ⇔Ω — the human and, or, not, implies, iff with an Ω operand: one statement,
        simplified together);
    a closed relation on ℚ[i] stays 𝔹 (decided by evaluation);
  * 𝔹 → Ω (prop) and Ω → 𝔹 (decide) are canonical coercions; decide loses information (a statement that is neither true nor
    false becomes ⍰), so it costs 2: where both readings fit, the one in Ω is chosen;  a list or pair literal is made to fit
    element by element ([x == 1, false] is a List(Prop)).
"""
import re, sys, syntax
from fractions import Fraction
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from syntax import show_type, label_class, label_set, label_text, CLASS_VARS, str_literal, is_static, pp_term
from base_b import val, gmul

class ClassError(Exception): pass

COV = {'𝔏', '𝔖', '𝔗', '𝔓'}
REL_R = {'≐ᴿ', '≠ᴿ', '≺ᴿ', '⩽ᴿ', '≻ᴿ', '⩾ᴿ'}
REL_Q = {'≐', '≠', '≺', '⩽', '≻', '⩾'}
CONN_O = {'∧Ω': '∧', '∨Ω': '∨', '¬Ω': '¬', '⇒Ω': '⇒', '⇔Ω': '⇔'}     # connectives on statements -> the connective their code uses
SETS = {'setb', 'enum', 'enumᴿ', '∈ᶜ', '∪ᶜ', '∩ᶜ', '∖ᶜ', '∁ᶜ', '≐ᶜ', '≠ᶜ', '⊆ᶜ'}      # definition sets (lib/sets.imo): a set term is a code
SET_RELATIONS = {'∈ᶜ', '≐ᶜ', '≠ᶜ', '⊆ᶜ'}                             # the operations on sets whose value is a statement
QUANTIFY = {'∀Ω', '∃Ω'}                                               # the statement quantifiers over a domain (lib/decide.imo): they bind as setb does
ENUM = ('enum', 'enumᴿ')
COERCION_COST = {'decide': 2, 'decideⱽ': 2, 'truthⱽ': 2}                                         # a lossy coercion costs more than a widening one
# the domains of free parameters (docs/predicates.md §2): the first number class (in this order) that contains the declared class
DOMAINS = [('𝔹', 7), ('ℕ', 6), ('ℤ', 5), ('ℚ', 3), ('ℤ[i]', 4), ('ℚ[i]', 2), ('ℝ', 1), ('ℝ[i]', 0)]

# the classes whose values have no literal in a statement: functions, sets that are given by programs, sequences, statements, values without a class
NO_LITERAL = {'→', '𝔖', '𝔗', 'Cls', 'Dset', 'Clsᶜ', 'Rel', '𝟏', 'Any', 'Stream', 'LList', 'Theorem', 'Ω', '𝔔', '𝔎', '𝕽', '𝒩'}
CODED = 'Clsᶜ'                          # a set over any other class that is written with a parameter: the code of its set term, as the sets over the number classes are
SET_WORDS = {'union', 'inter', 'setminus', '==', '/=', '<=', '<'}      # the operations and the relations of two sets

RECORDS = ('𝔎', '𝕽')                    # the records the checker fills in: the representation of a class (lib/class.imo), the operations of a ring or field on it
STATIC = '𝒩'                            # the kind of a static parameter of a class: a closed numeral, the 5 of Zmod(5) (docs/spec Definition 14.10)
FREE = '𝟏'                              # the class of the values whose class is forgotten
# the quantifiers whose binder takes its class from the set it ranges over
QUANT = {'hum:forall', 'hum:exists', '∀ₗ', '∃ₗ', '∀ⱽ', '∃ⱽ', '∀ₛ', '∃ₛ', '∀ᵦ', '∃ᵦ', '∀ₘ', '∃ₘ'}

class DemandError(RuntimeError):
    """raised (at run time) when the value of a free parameter is demanded"""

class PlaceholderError(DemandError):
    """raised (at run time) when a definition by `unknown` is demanded; its text is the whole diagnostic:  x unknown"""

def base_name(n):
    """the name x of a symbol x‹D› or x‹∈D› (any other name is its own)"""
    return n[:n.index('‹')] if n.endswith('›') and '‹' in n else n

def binder_name(x, D): return f'{x}‹∈{show_type(D)}›'
def is_binder(n): return n.endswith('›') and '‹∈' in n

def renamed(t, x, s):
    """the raw term t with the free variable x renamed s"""
    tag = t[0]
    if tag == 'var': return ('var', s) if t[1] == x else t
    if tag == 'app': return ('app', renamed(t[1], x, s), [renamed(a, x, s) for a in t[2]])
    if tag == 'lam': return t if any(n == x for n, _ in t[1]) else ('lam', t[1], renamed(t[2], x, s))
    if tag == 'asc': return ('asc', renamed(t[1], x, s), t[2])
    if tag == 'embed': return ('embed', t[1], renamed(t[2], x, s))
    return t

def applied_to(t, f):
    """the argument of the raw or checked term (f a), None when t is not of that form"""
    return t[2][0] if t[0] == 'app' and t[1] in (('var', f), ('var', 'hum:' + f)) and len(t[2]) == 1 else None

BUILTIN_CLASSES = {'→': 2, '𝒦': 0, '𝒮': 0}
BOTTOM = ('F', '⊥')                     # flexible class of an as-yet-unconstrained polymorphic constant

def K(name, *args): return ('K', name, tuple(args))
ARROW = '→'
def spoken(name):
    """a symbol as it is written in a message: a human name without the mark of its notation (hum:prefix not -> not)"""
    return name.removeprefix('hum:').removeprefix('prefix ')

PROP = K('Ω')
PARAM = K('Param')                      # the class of formal names (lib/param.imo)

def V(name): return ('var', name)
def A(f, *xs): return ('app', ('var', f), list(xs))
def L(c): return K('𝔏', c)

def term_to_type(t):
    if t[0] == 'var':
        return ('V', t[1]) if t[1] in CLASS_VARS else K(t[1])
    if t[0] == 'num' and is_static(t[1]): return K(t[1])
    if t[0] == 'app' and t[1][0] == 'var':
        return ('K', t[1][1], tuple(term_to_type(a) for a in t[2]))
    raise ClassError(f"not a class expression: {t}")

def chain(t):
    out = []
    while t[0] == 'K' and t[1] == ARROW:
        out.append(t[2][0]); t = t[2][1]
    return out, t

def mk_chain(ps, r):
    for p in reversed(ps): r = K(ARROW, p, r)
    return r

def is_open(c):
    """is a part of the class c not known (the elements of an empty set)?"""
    return c == BOTTOM or (c[0] == 'K' and any(map(is_open, c[2])))

def class_size(c): return 1 + sum(map(class_size, c[2])) if c[0] == 'K' else 1

def has_var(t):
    if t[0] == 'V': return True
    if t[0] == 'K': return any(has_var(a) for a in t[2])
    return False

def entry_hint(ts):
    """why  x in C |-> e  among these terms is no function: x has a value in its scope, so it is a maplet (docs/spec Definition 16.3)"""
    for t in ts:
        if t[0] == 'app' and t[1] == V('hum:maplet') and t[2][0][0] == 'asc' and t[2][0][1][0] == 'var':
            n = t[2][0][1][1]
            return f";  {n} has a value here, so  {n} in … |-> …  is an entry of a mapping with the key {n}, not a function: give the binder another name"
    return ''

def result_after(t, n):
    """what is left of a chain of arrows after n arguments"""
    ps, r = chain(t)
    return mk_chain(ps[n:], r) if n <= len(ps) else None

def has_empty(c):
    """does the class of no value (the elements of []) occur in a class?"""
    return c[0] == 'F' or (c[0] == 'K' and any(has_empty(a) for a in c[2]))

def bound_vars(c, S):
    """has every class variable of a pattern got its value?  (the values may be class variables of the definition that is checked)"""
    return c[1] in S if c[0] == 'V' else c[0] != 'K' or all(bound_vars(a, S) for a in c[2])

def has_label(c):
    """does a set stand in the place of a class in it?"""
    return label_set(c) is not None or (c[0] == 'K' and any(has_label(a) for a in c[2]))

def bound_in(t):
    """the names that the λs of a term bind"""
    if t[0] == 'app': return bound_in(t[1]).union(*map(bound_in, t[2]))
    if t[0] == 'lam': return {p[0] for p in t[1]} | bound_in(t[2])
    return bound_in(t[1]) if t[0] in ('asc', 'quote') else set()

def has_name(t, x):
    """does the name occur in the term?"""
    if t[0] == 'var': return t[1] == x
    if t[0] == 'app': return has_name(t[1], x) or any(has_name(a, x) for a in t[2])
    if t[0] in ('lam', 'embed'): return has_name(t[2], x)
    return t[0] in ('asc', 'quote') and has_name(t[1], x)

def conditional(t):
    """does the term contain a conditional on a statement?"""
    if t[0] == 'var': return t[1] == '⋔Ω'
    if t[0] == 'app': return conditional(t[1]) or any(conditional(a) for a in t[2])
    return t[0] == 'lam' and conditional(t[2])

def is_record_class(c): return c[0] == 'K' and c[1] in RECORDS and len(c[2]) == 1

def implicit(t):
    """The leading parameters of class 𝔎 C in a declaration are filled in by the checker: a function f ∶ 𝔎 α → α → … is applied to values
    only, and gets the record of their class (recognizer, encoder, decoder, equality, printer) in front of them.  -> (they, the rest)"""
    cs = []
    while t[0] == 'K' and t[1] == ARROW and is_record_class(t[2][0]):
        cs.append(t[2][0]); t = t[2][1]
    return cs, t

def ascii_digit(c): return chr(ord('0') + ord(c) - ord('₀')) if '₀' <= c <= '₉' else c
def undigit(n):
    """the name of a symbol of the program in the spec and the binary notation, where a digit belongs to a numeral: z₁ for z1"""
    return ''.join(chr(ord('₀') + ord(c) - ord('0')) if '0' <= c <= '9' else c for c in n)

def subst(t, S, flex=False):
    if t[0] == 'V':
        if t[1] in S: return S[t[1]]
        return BOTTOM if flex else t
    if t[0] == 'K': return ('K', t[1], tuple(subst(a, S, flex) for a in t[2]))
    return t

def num_class(text):
    """smallest class containing the value of a numeral written in base i-1"""
    B = (-1, 1)
    if '.' in text:
        a, b = text.split('.')
        bits, k = a + b, len(b)
    else:
        bits, k = text, 0
    z = val([int(c) for c in reversed(bits)])
    den = (1, 0)
    for _ in range(k): den = gmul(den, B)
    n = den[0] ** 2 + den[1] ** 2
    re = Fraction(z[0] * den[0] + z[1] * den[1], n)
    im = Fraction(z[1] * den[0] - z[0] * den[1], n)
    if im == 0:
        if re.denominator == 1: return K('ℕ') if re >= 0 else K('ℤ')
        return K('ℚ')
    return K('ℤ[i]') if (re.denominator == 1 and im.denominator == 1) else K('ℚ[i]')

class Checker:
    def __init__(self):
        self.classes = {**BUILTIN_CLASSES, CODED: 1}      # name -> arity
        self.statement_formers = set()          # symbols whose declared result is 𝒮
        self.sigs = {}                          # value symbol -> [class, ...]
        self.facts = []                         # (sub, super)
        self.eqs = {}                           # atom -> class
        self.coercions = []                     # symbols
        self.cov = set(COV)                     # the covariant class constructors: the built-in ones and those declared with (↗ C)
        self.defined = set()
        self.overloads = {}                     # human symbol -> [spec symbols]   (set by the human reader)
        self.free = {}                          # free parameter -> its domain code (0 ℂ … 6 ℕ), in declaration order
        self.program = {}                       # name the program defines -> (its declared class, number of its definitions, that of the library included)
        self.labelled = {}                      # the declarations with a set in the place of a class, as they are written
        self.guards = {}                        # free parameter -> the label and the set of its domain (docs/spec Definition 13.2)
        self.taken = {}                         # a function in a statement, h or h‹C› -> the classes of its arguments (pymo/quote.py), for the printer
        self.states = set()                     # the functions of the program that are not recursive and whose bodies contain a statement
        self.refused = set()                    # the names whose declaration has an error
        self.duties = []                        # the specifications of occupied names: the message of a refuted one, and the statement that the narrower domain is inside
        self.specified = False
        self.locals = {}                        # the classes of the variables around the term that is being elaborated
        self.undefined = set()                  # names the program declares and nothing defines: an error
        self.embedded = []                      # the symbols x‹D› built while the current statement is checked: [(symbol, D)]
        self.raw_taint = set()                  # program symbols whose definitions mention a free parameter (estimated before checking)
        self.taint = {}                         # program symbol -> does its checked body need the value of a free parameter?
        self.human = lambda n: n                # the human name of a spec symbol (set by the program)
        self.digits = {}                        # z₁ of the spec notation -> z1
        self.class_names = {}                   # human class name -> class
        self.statics = {}                       # class constructor -> which of its arguments are static parameters
        self.instances = []                     # the registered class records, (⊩ r) with r ∶ 𝔎 C or r ∶ 𝔎 α → … → 𝔎 (C α …)   (lib/class.imo)
        self.records = []                       # the records that the definition being checked takes as parameters: [(class, name)]
        self.widen = False                      # is a finite set or a mapping taken for the element of a larger class?
        self.pending = []                       # the binder symbols x‹∈D› that the definition being checked needs and that are not registered yet
        self.memo = None                        # what is known about the subterms of the definition being checked: see synth
        self.binders = set()                    # the names bound in the definition that is being checked
        self.why = None                         # why the last application was refused, when the reason is a class without a record
        self.system = None                      # the axiomatic system that the program installs (its name, is it formal?)   (lib/system.imo)
        self.unchecked = False                  # the program is a state of a trace, whose definitions are terms of the calculus without classes

    # ------------------------------------------------------------ class records
    def is_text(self, c):
        """is c a class of texts (the values are words over the code points)?"""
        c, ch = self.norm(c), self.norm(K('𝕮'))
        return c == ch or (c[0] == 'K' and c[1] == '𝔏' and c[2][0] == ch)

    def record(self, c):
        """the record of the class c, built from the registered ones; an error names the class that has none"""
        return self.instance(K('𝔎', c))

    def instance(self, want):
        """the value of a class of records, 𝔎 c or 𝕽 c, that the registered ones give"""
        want = self.norm(want)
        if not is_record_class(want): raise ClassError(f"{show_type(want)} is not a class of records")
        kind, c = want[1], want[2][0]
        if kind == '𝔎':
            if c == BOTTOM: return V('∅ᴷ')                       # the class of no value (the elements of an empty list): any record serves
            if c[0] == 'K' and not c[2] and is_static(c[1]): return A('stᴷ', ('num', c[1]))
        for d, n in self.records:
            if d == want: return V(n)
        inner = None
        for r in self.instances:
            for e in self.sigs.get(r, []):
                ps, res = chain(e)
                if not (res[0] == 'K' and res[1] == kind and len(res[2]) == 1): continue
                S = {}
                if not self.match(res[2][0], c, S, 'eq'): continue
                try:
                    args = []
                    for p in ps:
                        if not is_record_class(p): raise ClassError(f"the record {r} takes a parameter of class {show_type(p)}")
                        args.append(self.instance(subst(p, S, True)))
                    return ('app', V(r), args) if args else V(r)
                except ClassError as x: inner = x
        if inner is not None: raise inner
        raise ClassError(f"the class {show_type(c)} has no representation: its values have no code" if kind == '𝔎'
                           else f"no ring or field operations are registered for the class {show_type(c)}")

    # ------------------------------------------------------------ classes
    def norm(self, t):
        if t[0] == 'K':
            if not t[2]: return self.norm(self.eqs[t[1]]) if t[1] in self.eqs else t
            a = tuple(self.norm(x) for x in t[2])
            # a definition set over a number class is a statement about its elements (lib/sets.imo), over any other class a guard
            if t[1] == 'Cls' and a[0][0] == 'K' and self.domain(a[0]) is None: return ('K', 'Dset', a)
            return ('K', t[1], a)
        return t

    def wf(self, t):
        if t[0] in ('V', 'F'): return
        name, args = t[1], t[2]
        if name not in self.classes: raise ClassError(f"undeclared class {name}")
        if self.classes[name] != len(args):
            raise ClassError(f"class {name} takes {self.classes[name]} argument(s), got {len(args)}")
        fixed = self.statics.get(name, ())
        for i, a in enumerate(args):
            if i >= len(fixed) or not fixed[i]: self.wf(a)
            elif not (a[0] == 'V' or (a[0] == 'K' and not a[2] and is_static(a[1]))):
                raise ClassError(f"the argument {i + 1} of {name} is a static parameter, a number that is written out, not the class {show_type(a)}")

    def flexeq(self, x, y):
        """the same class, where the flexible class ⊥ (an unconstrained polymorphic constant, e.g. emptydict ∶ Dict α) equals anything"""
        if x == y or x == BOTTOM or y == BOTTOM: return True
        return (x[0] == 'K' and y[0] == 'K' and x[1] == y[1] and len(x[2]) == len(y[2])
                and all(self.flexeq(p, q) for p, q in zip(x[2], y[2])))

    def leq(self, a, b, seen=frozenset()):
        a, b = self.norm(a), self.norm(b)
        if a == b or a == BOTTOM: return True
        if a[0] == 'K' and b[0] == 'K' and a[1] == b[1] and a[2] and len(a[2]) == len(b[2]):
            if a[1] == ARROW:
                if self.leq(b[2][0], a[2][0], seen) and self.leq(a[2][1], b[2][1], seen): return True
            elif a[1] in self.cov:
                if all(self.leq(x, y, seen) for x, y in zip(a[2], b[2])): return True
            elif self.flexeq(a, b): return True              # an invariant constructor: equal classes (a flexible ⊥ inside equals anything)
        for x, y in self.facts:
            if self.norm(x) == a and (a, y) not in seen:
                if self.leq(y, b, seen | {(a, y)}): return True
        return False

    def ups(self, a):
        """a and every class that contains it, by the declared subclass facts"""
        out, todo = [], [self.norm(a)]
        while todo:
            c = todo.pop()
            if c in out: continue
            out.append(c)
            todo += [self.norm(y) for x, y in self.facts if self.norm(x) == c]
        return out

    def join(self, a, b):
        """the least class containing both a and b (e.g. ℤ[i] and ℚ give ℚ[i]); None if there is none or it is not unique"""
        a, b = self.norm(a), self.norm(b)
        if a[0] == 'K' and b[0] == 'K' and a[1] == b[1] and a[1] in self.cov and a[2] and len(a[2]) == len(b[2]):      # 𝔏 x and 𝔏 y: 𝔏 (x ∨ y)
            js = [x if self.leq(y, x) else y if self.leq(x, y) else self.join(x, y) for x, y in zip(a[2], b[2])]
            return None if any(j is None for j in js) else ('K', a[1], tuple(js))
        ub = self.ups(b)
        common = [c for c in self.ups(a) if c in ub]
        least = [c for c in common if not any(d != c and self.leq(d, c) for d in common)]
        return least[0] if len(least) == 1 else None

    def match(self, p, a, S, mode):
        """match pattern p (may contain class variables) against actual class a; mode: pos (a <= p), neg (p <= a), eq"""
        p, a = self.norm(p), self.norm(a)
        if p[0] == 'V':
            if p[1] in S:
                b = S[p[1]]
                if a == BOTTOM: return True
                if b == BOTTOM: S[p[1]] = a; return True
                if mode == 'eq': return self.flexeq(b, a)
                if self.leq(a, b): return True
                if self.leq(b, a):
                    if mode == 'pos': S[p[1]] = a
                    return True
                if mode == 'pos':                       # two classes neither of which contains the other: their least common superclass
                    j = self.join(a, b)
                    if j is not None: S[p[1]] = j; return True
                return False
            S[p[1]] = a
            return True
        if not has_var(p):
            if a == BOTTOM: return True
            return {'pos': self.leq(a, p), 'neg': self.leq(p, a), 'eq': self.flexeq(p, a)}[mode]
        if a == BOTTOM: return True
        if a[0] == 'K' and a[1] == p[1] and len(a[2]) == len(p[2]):
            S0 = dict(S); ok = True
            for i, (pp, aa) in enumerate(zip(p[2], a[2])):
                if p[1] == ARROW: m = ({'pos': 'neg', 'neg': 'pos', 'eq': 'eq'}[mode] if i == 0 else mode)
                elif p[1] in self.cov: m = mode
                else: m = 'eq'
                if not self.match(pp, aa, S, m): ok = False; break
            if ok: return True
            S.clear(); S.update(S0)
        if mode == 'pos':
            for x, y in self.facts:
                if self.norm(x) == a:
                    S0 = dict(S)
                    if self.match(p, y, S, mode): return True
                    S.clear(); S.update(S0)
        return False

    def domain(self, t):
        """the domain code of a free parameter of class t (docs/predicates.md §2): the first number class, in the order ℕ ℤ ℚ ℤ[i] ℚ[i]
        ℝ ℝ[i], that contains t (a class declared below a number class, (⊆ Foo ℕ), has that domain); None when there is none"""
        t = self.norm(t)
        if t[0] != 'K' or t[1] == '𝕮' or has_var(t): return None      # (a character is a natural number that is written as a character)
        for name, k in DOMAINS:
            if name in self.classes and self.leq(t, K(name)): return k
        return None

    def symbol_domain(self, t):
        """the domain of a symbol: that of its number class, 7 for a statement too, 8 for every other class without variables (docs/spec Definition 13.2)"""
        t = self.norm(t)
        if t[0] != 'K' or has_var(t): return None
        k = self.domain(t)
        return k if k is not None else 7 if t == PROP else 8

    def datum(self, t):
        """a class other than the number classes whose values are written as literals in a statement: a class with a record, built from such classes"""
        t = self.norm(t)
        if t[0] != 'K' or t[1] in NO_LITERAL or self.domain(K(t[1])) is not None: return False
        for x in t[2]:
            if x[0] == 'K' and not x[2] and is_static(x[1]): continue
            k = self.domain(x)
            if not (k is not None and k > 1) and not self.datum(x): return False
        try: self.record(t)
        except ClassError: return False
        return True

    def size(self, t):
        """the number of the values of a class, when it is known to be at most a million"""
        few = lambda n: n if n is not None and n <= 1_000_000 else None
        t = self.norm(t)
        if t[0] != 'K': return None
        n, a = t[1], t[2]
        if n == '𝔹': return 2
        if n in ('Verdict', '𝔒'): return 3
        if n == 'Zmod':
            if a[0][0] != 'K': return None
            re, im = val([int(c) for c in reversed(a[0][1])])
            return few(re) if im == 0 and re >= 0 else None
        if n in ('𝔓', 'Sum'):
            x, y = self.size(a[0]), self.size(a[1])
            return None if x is None or y is None else few(x * y if n == '𝔓' else x + y)
        if n == 'Set':
            k = self.size(a[0])
            return 1 << k if k is not None and k < 20 else None
        return None

    # ------------------------------------------------------------ sets in the place of classes
    def settle(self, c, env):
        """the class c with the class of the elements for every set in it"""
        if label_set(c) is not None: return self.set_of_label(c, env)[0]
        return ('K', c[1], tuple(self.settle(x, env) for x in c[2])) if c[0] == 'K' else c

    def set_of_label(self, c, env):
        """the class of the elements of the set of a label, and the checked set"""
        text, raw = label_text(c), label_set(c)
        if raw[0] == 'var' and raw[1] not in env and raw[1] not in self.locals and raw[1] not in self.sigs:
            raise ClassError(f"{text} is neither a class nor a set that is declared")
        s, k, checked = self.elaborate(raw, env), None, None
        while True:
            memo, self.memo, self.pending = self.memo, {}, []
            try: k, checked = self.synth(s, dict(self.locals))
            except ClassError:
                if not self.pending: raise
            finally: self.memo = memo
            if not self.pending: break
            wanted, self.pending = self.pending, []
            for x, D in wanted: self.symbol(x, D, True)
        d, n = self.member_class(k), self.norm(k)
        if d is None or n[1] == '𝔏': raise ClassError(f"{text} stands in the place of a class and is not a set, but of class {show_type(k)}")
        return d, checked

    def with_labels(self, c, params, body):
        """the definition of a function or a value that is declared with sets in the place of classes: its value is said to be in its set, and its
        arguments are checked (docs/spec Definitions 7.3 and 9.4)"""
        ps, r = chain(c)
        last = max((i + 1 for i, p in enumerate(ps) if label_set(p) is not None), default=0)
        names = list(params)
        while len(names) < (len(ps) if label_set(r) is not None else last):
            if body[0] == 'lam' and body[1][0][1] is None:
                names.append(body[1][0][0]); body = ('lam', body[1][1:], body[2]) if body[1][1:] else body[2]; continue
            x = 'x'
            while x in names or has_name(body, x): x += '′'
            names.append(x)
            if body[0] == 'app' and body[1] not in (V('hum:label'), V('hum:guarded')): body = ('app', body[1], body[2] + [V(x)])
            else: body = ('app', body, [V(x)])
        def clash(s):
            for n in names:
                if has_name(s, n): raise ClassError(f"{n} is a parameter here, and the set of a declaration uses that name")
        s = label_set(r)
        if s is not None: clash(s); body = A('hum:label', ('str', label_text(r)), s, body)
        for i in reversed(range(last)):
            s = label_set(ps[i])
            if s is not None: clash(s); body = A('hum:guarded', ('str', label_text(ps[i])), s, V(names[i]), body)
        return names, body

    def specify(self, n, D, c):
        """a name that is declared with a set as its domain is specified over D: the set has to contain D (docs/spec Definition 13.2 (a), (b))"""
        l = self.labelled.get(n)
        if l is None or n not in self.program or l == D or label_set(l) is None: return
        x, s = 'x′', label_set(D)
        inside = A('hum:member', V(x), label_set(l))
        holds = inside if s is None else A('⇒Ω', A('hum:member', V(x), s), inside)
        every = A('hum:forall', ('lam', [(x, c)], holds), ('asc', V('everyᴷ'), K('Dset', c)))
        here = self.hum_class_name(D) if s is None else label_text(D)
        self.duties.append((f"{self.human(n)} ranges over {here} here, which is not inside {label_text(l)}, the set of its declaration", every))

    def hum_class_name(self, D):
        """the human name of a class, as it is written in a program"""
        return min((h for h, c in self.class_names.items() if K(c) == D), default=show_type(D))

    def labelled_symbol(self, n, D, env):
        """the symbol of an ascribed name; the domain may be a set, which mentions no free parameter"""
        c = self.settle(D, env)
        self.specify(n, D, c)
        if label_set(D) is None: return self.symbol(n, c)
        s = self.set_of_label(D, env)[1]
        self.ground_label(n, s)
        return self.symbol(n, c, guard=(show_type(D), s))

    def ground_label(self, n, s):
        if self.symbolic(s, {}): raise ClassError(f"the domain of the free parameter {n} mentions a free parameter")

    def states_in(self, t):
        """does the checked body contain a statement, or a function of the program with one?"""
        if t[0] == 'quote': return True
        if t[0] == 'var': return t[1] in self.states
        if t[0] == 'app': return self.states_in(t[1]) or any(self.states_in(a) for a in t[2])
        return t[0] == 'lam' and self.states_in(t[2])

    def of_reals(self, name):
        """has the function a real or complex argument?"""
        v = self.sigs.get(name, [])
        return len(v) == 1 and any((k := self.domain(p)) is not None and k <= 1 for p in chain(v[0])[0])

    # ------------------------------------------------------------ the class of a checked term
    def class_of(self, t, loc):
        """the class of a checked term: the records that stand in front of the arguments are left out, as they are when it is written; None when it has none"""
        try: return self.synth(self.written(t), loc)[0]
        except ClassError: return None

    def written(self, t):
        if t[0] == 'app':
            k = self.records_of(t[1][1], len(t[2])) if t[1][0] == 'var' else 0
            return ('app', self.written(t[1]), [self.written(a) for a in t[2][k:]])
        if t[0] == 'lam': return ('lam', t[1], self.written(t[2]))
        return self.written(t[1]) if t[0] == 'quote' else t

    def records_of(self, h, n):
        """the number of records in front of the n arguments of the checked application of h"""
        return max((k for k in (len(implicit(e)[0]) for e in self.sigs.get(h, [])) if k <= n), default=0)

    # ------------------------------------------------------------ free parameters
    def check_symbol(self, t):
        k = self.symbol_domain(t)
        if k is None: raise ClassError(f"a free parameter ranges over a class without variables, not over {show_type(t)}")
        return k

    def check_domain(self, t, what='a free parameter ranges over'):
        k = self.domain(t)
        if k is None:
            raise ClassError(f"{what} a number class (a class below ℕ ℤ ℚ ℤ[i] ℚ[i] ℝ ℝ[i] — human "
                               f"\\NN \\ZZ \\QQ \\Z \\Q \\RR \\CC), not over {show_type(t)}")
        return k

    def over_domain(self, f, args):
        """is it a quantifier over a whole number class, or over 𝔹, without a budget?"""
        return (f in (V('hum:forall'), V('hum:exists')) and len(args) == 2 and args[1][0] == 'asc' and args[1][1] == V('everyᴷ')
                and args[0][0] == 'lam' and len(args[0][1]) == 1 and args[0][1][0][1] is not None
                and (self.domain(args[0][1][0][1]) is not None or self.datum(args[0][1][0][1])))

    def guarded(self, c):
        """is c a class whose definition sets are guards: a class without variables that is not a number class?"""
        return self.norm(c)[0] == 'K' and self.domain(c) is None

    def install(self, name, formal):
        """the program installs a system.  Under a formal one the views of a statement have relative classes, and a statement has no verdict"""
        self.system = (name, formal)
        if formal:
            for view in ('alternatives', 'verdict_pair', 'verdict_pair_at'):
                self.sigs[view] = [mk_chain(chain(t)[0], K('Rel', chain(t)[1])) for t in self.sigs.get(view, [])]
            self.coercions = [c for c in self.coercions if c != 'truthⱽ']

    def plain(self, t):
        """a relative class Rel(C) has the values, the codes and the printer of C (docs/spec Definition 10.15)"""
        t = self.norm(t)
        if t[0] != 'K': return t
        return self.plain(t[2][0]) if t[1] == 'Rel' else ('K', t[1], tuple(map(self.plain, t[2])))

    def compared(self, f, args):
        """the nominal comparison of two classes (docs/spec Definition 12.3): the same class expression, decided when the program is checked"""
        same = {'hum:!=': True, 'hum:==': True, 'hum:/!=': False, 'hum:/=': False}.get(f[1]) if f[0] == 'var' and len(args) == 2 else None
        if same is None: return None
        a, b = self.class_term(args[0]), self.class_term(args[1])
        return None if a is None or b is None else (self.norm(a) == self.norm(b)) == same

    def class_term(self, t):
        """a term that is the human spelling of a class: \\NN, List(\\NN)"""
        if t[0] == 'var': return K(self.class_names[t[1]]) if t[1] in self.class_names else None
        if t[0] != 'app' or t[1][0] != 'var' or t[1][1] not in self.class_names: return None
        a, c = [self.class_term(x) for x in t[2]], self.class_names[t[1][1]]
        return None if None in a or self.classes.get(c) != len(a) else K(c, *a)

    def names(self, name, literal):
        """is the string `literal` the name of the declared symbol `name`?  (its spec or its human name; x for x‹D›)"""
        return literal in (name, self.human(name), base_name(name))

    def embeds(self, a, b):
        """is there a registered embedding of the class a in the class b — a chain of subclass facts, or one canonical coercion that
        loses nothing (ℚ → ℝ) between two such chains?"""
        if self.leq(a, b): return True
        for c in self.coercions:
            if c in COERCION_COST: continue
            for e in self.sigs[c]:
                ps, r = chain(e)
                if len(ps) == 1 and self.leq(a, ps[0]) and self.leq(r, b): return True
        return False

    def symbol(self, name, D, binder=False, guard=None):
        """the symbol σ(name, D) of an embedded declaration or an ascribed name: its spec name (x, or x‹D›); for the name that a set-builder
        binds (binder) x‹∈D›, which is never a free parameter.  guard: the label and the set S of elements of D, for σ(name, S)"""
        self.wf(D)
        k = self.check_symbol(D)
        label = None if guard is None else guard[0]
        if name in self.program:
            c = self.program[name][0]
            if name in self.free and self.same(c, D) and not binder and self.guards.get(name, (None,))[0] == label: return name      # the registered parameter itself
            if not self.embeds(D, c):
                what = 'a free parameter' if name in self.free else 'defined'
                raise ClassError(f"name occupied: {name} is {what} in {show_type(c)}, which does not contain {show_type(D)}")
        if guard is None:
            n = self.known_symbol(name, D, binder)              # one symbol for each name and class
            if n is not None: return n
            n = binder_name(name, D) if binder else f'{name}‹{show_type(D)}›'
        else:
            for m in self.free:
                if base_name(m) == name and m not in self.program and self.guards.get(m, (None,))[0] == label: return m
            n = f"{name}‹{show_type(D)}∣{'′' * (sum(m.startswith(name + '‹') for m in self.free) + 1)}›"
            self.guards[n] = guard
        self.free[n] = k; self.sigs[n] = [D]; self.embedded.append((n, D))
        return n

    def named_symbol(self, n):
        """is n the name of a symbol with its domain, x‹D› or x‹∈D›, that the output of a program mentions?  Its name is its declaration"""
        m = re.match('([^‹›]+)‹(∈?)([^∣]+)›$', n)
        if not m: return False
        try: D = syntax.parse_class(''.join(map(ascii_digit, m[3])))
        except (AssertionError, IndexError, SyntaxError): return False
        return self.symbol(m[1], D, bool(m[2])) == n

    def same(self, c, D): return self.leq(c, D) and self.leq(D, c)

    def known_symbol(self, name, D, binder):
        """the symbol of this name and class that is built already"""
        return next((n for n in self.free if n not in self.program and base_name(n) == name and is_binder(n) == binder and n not in self.guards
                     and self.same(self.sigs[n][0], D)), None)

    def over_set(self, loc, universal, x, D, S, body):
        """(forall x in S . φ) or (exists …) over a set S of numbers, as the statement that the quantifier over the class of its elements makes:
        ∀x. x ∈ S ⇒ φ, ∃x. x ∈ S ∧ φ.  The symbol x is registered when the definition has been read (`pending`), and it is read again"""
        s = self.known_symbol(x, D, True)
        if s is None:
            self.pending.append((x, D)); raise ClassError(f"the symbol {x} is not registered")
        inside = A('hum:member', V(s), S)
        return self.synth(A('∀Ω' if universal else '∃Ω', V(s), A('⇒Ω' if universal else '∧Ω', inside, renamed(body, x, s))), loc)

    def symbolic(self, t, loc, bound=frozenset()):
        """does the value of the (checked) term t depend on a symbol — a free parameter, or a name that a quantifier or a set-builder around t binds?
        (docs/spec Definition 13.3: such a term is a statement, not a verdict.)  A variable whose value is a statement or a set may contain one"""
        tag = t[0]
        if tag == 'var':
            n = t[1]
            if n in loc: return self.is_prop(loc[n]) or self.is_set(loc[n])
            return n not in bound and (n in self.free or n in self.raw_taint)
        if tag == 'app':
            f, args = t[1], t[2]
            if f == V('setbᴰ') and len(args) == 6: return any(self.symbolic(a, loc, bound) for a in args[:4])
            if f[0] == 'var' and (f[1] == 'setb' or f[1] in QUANTIFY) and len(args) == 2 and args[0][0] == 'var':
                return self.symbolic(args[1], loc, bound | {args[0][1]})
            return self.symbolic(f, loc, bound) or any(self.symbolic(a, loc, bound) for a in args)
        if tag == 'lam': return self.symbolic(t[2], loc, bound | {p[0] for p in t[1]})
        if tag == 'quote': return self.symbolic(t[1], loc, bound)
        return False

    def is_open(self, t):
        """does the (checked) statement t contain a symbol or a quantifier?"""
        def quantified(t):
            if t[0] == 'var': return t[1] in QUANTIFY
            if t[0] == 'app': return quantified(t[1]) or any(quantified(a) for a in t[2])
            return t[0] in ('lam', 'quote') and quantified(t[2] if t[0] == 'lam' else t[1])
        return self.symbolic(t, {}) or quantified(t)

    def elaborate(self, t, env):
        """the raw term t with its symbols built, before any class is inferred: an ascribed name ((sym "x") in D) becomes the symbol
        σ(x, D), and the names of an embedded declaration are replaced by their symbols in its statement — ('embed', [], φ) remains, so
        that synth can check that φ is one.  env: name -> the symbol it stands for, or None where a λ or a parameter binds it"""
        tag = t[0]
        if tag == 'var': return ('var', env[t[1]]) if env.get(t[1]) is not None else t
        if tag == 'app':
            f, args = t[1], t[2]
            if self.over_domain(f, args):                        # forall x in D . φ over a domain: a statement with the symbol x, which the quantifier binds
                (n, D), b = args[0][1][0], args[0][2]
                s = self.symbol(n, D, True)
                return A('∀Ω' if f == V('hum:forall') else '∃Ω', V(s), self.elaborate(b, {**env, n: s}))
            same = self.compared(f, args)
            if same is not None: return V('⊤' if same else '⊥')
            if f == V('hum:setb') and len(args) == 3: args = args[:2]
            return ('app', self.elaborate(f, env), [self.elaborate(a, env) for a in args])
        if tag == 'lam':
            around, bs, body = self.locals, [], t[2]
            try:
                self.locals = dict(around)
                for n, c in t[1]:
                    c = None if c is None else self.settle(c, env)
                    self.locals[n] = c if c is not None else BOTTOM; bs.append((n, c))
                for n, c in reversed(t[1]):
                    s = None if c is None else label_set(c)
                    if s is None: continue
                    if any(has_name(s, m) for m, _ in t[1]): raise ClassError(f"the set of the binder {n} uses the name of a binder beside it")
                    body = A('hum:guarded', ('str', label_text(c)), s, V(n), body)
                return ('lam', bs, self.elaborate(body, {**env, **{p[0]: None for p in t[1]}}))
            finally: self.locals = around
        if tag == 'embed': return self.elaborate_embedded(t, env)
        if tag == 'asc':
            e, D = t[1], t[2]
            if applied_to(e, 'sym') is not None and 'sym' not in env and self.norm(D) != PARAM:     # the symbolic conversion
                n = str_literal(applied_to(e, 'sym'))
                if n is None: raise ClassError("name mismatch: the name of a symbol is written as a string literal:  (sym \"x\") in <class>")
                return V(self.labelled_symbol(n, D, env))
            if has_label(D):                                     # e in S, e in S -> T
                c = self.settle(D, env)
                ps, body = self.with_labels(D, [], e)
                if ps: body = ('lam', list(zip(ps, chain(c)[0])), body)
                return ('asc', self.elaborate(body, env), c)
            return ('asc', self.elaborate(e, env), D)
        return t

    def elaborate_embedded(self, t, env):
        names, b = t[1], t[2]
        builds = len(names) == 1 and b[0] == 'app' and b[1] in (V('setb'), V('hum:setb')) and b[2][:1] == [V(names[0][0])]
        text = b[2][2] if builds and len(b[2]) > 2 and b[2][2][0] == 'str' else None
        if any(label_set(D) is not None for _, D in names):      # { x in S | φ } is { x in C | x ∈ S ∧ φ };  [{(sym "x") in S}] φ has a symbol with the domain S
            if builds:
                (n, D), s = names[0], label_set(names[0][1])
                if has_name(s, n): raise ClassError(f"the set of the binder {n} uses the name {n}")
                c = self.settle(D, env)
                self.specify(n, D, c)
                new = [b[2][0], A('hum:and', A('hum:member', V(n), s), b[2][1])]
                if text is not None: new.append(('str', f'member({n}, {label_text(D)}) and ({text[1]})'))
                self.specified = True
                try: return self.elaborate(('embed', [(n, c)], ('app', b[1], new)), env)
                finally: self.specified = False
            m = {}
            for n, D in names:
                if n in m: raise ClassError(f"name occupied: the embedded declaration names {n} twice")
                m[n] = self.labelled_symbol(n, D, env)
            return ('embed', [], self.elaborate(b, {**env, **m}))
        if builds and self.guarded(names[0][1]):                 # { x in C | φ } over a class of codes: a guard, printed with the text of φ
            n, D = names[0]; self.wf(D)
            guard = self.elaborate(('lam', [(n, D)], A('asⱽ', b[2][1])), env)
            parts = [('str', n), text if text is not None else ('str', pp_term(b[2][1])), guard]
            if not self.datum(D): return A('built_setᴰ', *parts)
            s = self.symbol(n, D, True)                          # φ about the symbol x too: when this statement is solved, the set is the finite set of its solutions
            return A('setbᴰ', *parts, V(s), self.elaborate(b[2][1], {**env, n: s}))
        m = {}
        for n, D in names:
            if n in m: raise ClassError(f"name occupied: the embedded declaration names {n} twice")
            if not self.specified: self.specify(n, D, D)
            m[n] = self.symbol(n, D, builds)
        return ('embed', [], self.elaborate(b, {**env, **m}))

    def needs_free(self, name):
        """is `name` a free parameter, or a program symbol whose value needs the value of one?"""
        if name in self.free: return True
        return self.taint[name] if name in self.taint else name in self.raw_taint

    def mentions(self, t, bound=frozenset(), inside_quotes=False):
        """does the (checked) term t mention a free parameter (or a symbol that needs one) — outside quoted statements unless asked?"""
        tag = t[0]
        if tag == 'var': return t[1] not in bound and self.needs_free(t[1])
        if t[0] == 'app' and t[1] == V('setbᴰ') and len(t[2]) == 6:      # (the statement about the symbol of a set-builder is a code)
            return any(self.mentions(a, bound, inside_quotes) for a in t[2][:4])
        if tag == 'app': return self.mentions(t[1], bound, inside_quotes) or any(self.mentions(a, bound, inside_quotes) for a in t[2])
        if tag == 'lam': return self.mentions(t[2], bound | {p[0] for p in t[1]}, inside_quotes)
        if tag == 'quote': return inside_quotes and self.mentions(t[1], bound, inside_quotes)
        return False

    def is_prop(self, c): return self.norm(c) == PROP

    def enum_name(self, c):
        """the symbol of an enumeration of class c: elements of ℝ and ℝ[i] are compared by ≐ᴿ"""
        d = c if c == BOTTOM else self.norm(c)[2][0]
        return 'enum' if d == BOTTOM or self.leq(d, K('ℚ[i]')) else 'enumᴿ'

    def is_set(self, c):
        c = self.norm(c)
        return c[0] == 'K' and c[1] in ('Cls', CODED)

    def set_elem(self, c):
        """the class of the elements of a set over a number class, or None"""
        return self.norm(c)[2][0] if self.is_set(c) else None

    def pure_set(self, c):
        """is c a class of finite sets of finite sets … whose innermost elements are none or pure sets?"""
        c = self.norm(c)
        return c == BOTTOM or (c[0] == 'K' and (c == K('HF') or (c[1] in ('Set', 'Cls') and self.pure_set(c[2][0]))))

    def member_class(self, c):
        """the class of the elements of a set, a list, or a class of any other kind of collection"""
        c = self.norm(c)
        return c[2][0] if c[0] == 'K' and c[1] in ('Cls', 'Dset', 'Set', '𝔏') else None

    def mapping(self, loc, h):
        """the class of a function-like value that is a mapping, Map α β"""
        c = loc[h] if h in loc else self.sigs[h][0] if len(self.sigs.get(h, [])) == 1 else None
        c = None if c is None else self.norm(c)
        return c[2] if c is not None and c[0] == 'K' and c[1] == 'Map' else None

    def apply_map(self, a, b, f, args):
        """the application of a mapping to an argument (docs/spec Definition 9.4)"""
        if len(args) != 1: raise ClassError("a mapping is applied to one argument")
        x = self.fit(args[0][1], args[0][0], a)
        if x is None: raise ClassError(f"a mapping on {show_type(a)} is applied to an argument of class {show_type(args[0][0])}")
        return b, A('apᴹ', self.record(a), self.record(b), f, x)

    # ------------------------------------------------------------ declarations and facts
    def declare(self, name, t):
        ps, r = chain(t)
        if r == K('𝒦'):
            if any(p not in (K('𝒦'), K(STATIC)) for p in ps): raise ClassError(f"{name}: a class constructor takes classes and static parameters only")
            if K(STATIC) in ps: self.statics[name] = [p == K(STATIC) for p in ps]
            self.classes[name] = len(ps); return
        if r == K('𝒮'):
            self.statement_formers.add(name); return
        self.wf(t)
        self.sigs.setdefault(name, [])
        if t not in self.sigs[name]: self.sigs[name].append(t)

    def fact(self, term):
        if term[0] != 'app' or term[1][0] != 'var' or term[1][1] not in self.statement_formers:
            raise ClassError(f"not a declared statement: {term}")
        head, args = term[1][1], term[2]
        if head == '⊆':
            a, b = term_to_type(args[0]), term_to_type(args[1]); self.wf(a); self.wf(b)
            self.facts.append((a, b))
        elif head == '≣':
            a, b = term_to_type(args[0]), term_to_type(args[1]); self.wf(a); self.wf(b)
            assert a[0] == 'K' and not a[2], "class equation: left side must be an atomic class"
            self.eqs[a[1]] = b
        elif head == '↗':
            n = args[0][1]
            if self.classes.get(n, 0) < 1: raise ClassError(f"covariant: {n} is not a class constructor")
            self.cov.add(n)
        elif head == '↪':
            f = args[0][1]
            if f not in self.sigs: raise ClassError(f"coercion {f} is not declared")
            self.coercions.append(f)
        elif head == '⊩':
            if args[0][0] != 'var' or args[0][1] not in self.sigs: raise ClassError("a class record is registered by its name, after its declaration")
            self.instances.append(args[0][1])
        else:
            raise ClassError(f"unknown statement {head}")

    # ------------------------------------------------------------ terms
    def entries_for(self, head):
        """candidate (symbol, class) pairs for a head symbol"""
        names = self.overloads.get(head, [head]) if head not in self.local_names else [head]
        out = []
        for n in names:
            if n not in self.sigs and not self.named_symbol(n):
                raise ClassError(f"the declaration of {n} is refused, so it has no value here" if n in self.refused else f"undeclared symbol {n}")
            out += [(n, e) for e in self.sigs[n]]
        return out

    def best_coercion(self, p, c, S):
        """the coercion that takes a term of class c into the pattern p, with the least result:  (its symbol, the substitution) or None"""
        best = None
        for f in self.coercions:
            for ce in self.sigs[f]:
                cps, cr = chain(ce)
                if len(cps) != 1: continue
                S1 = dict(S)
                if self.leq(c, cps[0]) and self.match(p, subst(cr, {}), S1, 'pos') and (best is None or self.leq(cr, best[1])): best = (f, cr, S1)
        return None if best is None else (best[0], best[2])

    def try_apply(self, entry, args, want=None):
        """apply a class `entry` to args [(class, term)].  -> (result class, new args, cost) or None"""
        recs, rest = implicit(entry)
        if want is not None and any(has_var(c) for c in recs):   # the class that the result is declared to have goes first:  of_int(1) in Zmod(5)
            r, S = result_after(rest, len(args)), {}
            if r is not None and self.match(r, want, S, 'eq'):
                got = self.apply_with(recs, rest, args, S)
                if got is not None: return got
        return self.apply_with(recs, rest, args, {})

    def apply_with(self, recs, t, args, S):
        """the application of a function of class t to the arguments, under a substitution, with the records that stand in front of them"""
        cost, new = 0, []
        for c, term in args:
            t = self.norm(t)
            if not (t[0] == 'K' and t[1] == ARROW): return None
            p = t[2][0]
            if self.match(p, c, S, 'pos'): new.append(term)
            else:
                best = self.best_coercion(p, c, S)
                if best is not None:
                    if best[0] == 'decideⱽ' and self.free_truth(term, c):
                        x = self.human(term[1])
                        self.why = f"{x} is a verdict, which may be undetermined, and here a truth value is needed:  {x} == true  is one"
                        return None
                    S.clear(); S.update(best[1])
                    new.append(('quote', term, {}) if self.is_prop(p) and self.free_truth(term, c) else A(best[0], term)); cost += COERCION_COST.get(best[0], 1)
                else:
                    x = self.finite_set(p, c, term, S)
                    if x is None: return None
                    new.append(x); cost += 1
            t = t[2][1]                     # keep class variables open: later arguments may still widen them (join)
        if recs:
            front = []
            for c in recs:
                if args and not bound_vars(c, S):
                    self.why = "the class of the result is not determined by the arguments: say it with  in"; return None
                try: front.append(self.instance(subst(c, S, True)))
                except ClassError as e: self.why = str(e); return None
            new = front + new
        return subst(t, S, flex=True), new, cost

    def finite_set(self, p, got, term, S):
        """a set { a, b, … } of numbers where a finite set, Set α, is expected; a finite set or a mapping where a larger class of them is"""
        g = self.norm(got)
        if g[0] == 'K' and g[1] in ('Set', 'Map'):
            if not self.widen: return None
            w = subst(p, S)
            return None if w[0] != 'K' or has_var(w) else self.fit(term, got, w)
        d = self.set_elem(got)
        if d is None or not (term[0] == 'quote' and term[1][0] == 'app' and term[1][1][0] == 'var' and term[1][1][1] in ENUM): return None
        p1, S1 = self.norm(p), dict(S)
        if not (p1[0] == 'K' and p1[1] == 'Set') or not self.match(p1[2][0], d, S1, 'pos'): return None
        x = self.fit(term, got, subst(p, S1))
        if x is not None: S.clear(); S.update(S1)
        return x

    def resolve_app(self, head, args, label, want=None):
        if len(args) == 2:
            (a, x), (b, y) = args
            m, n, word = self.norm(a), self.norm(b), label.removeprefix('hum:')
            if m[0] == 'K' and n[0] == 'K':
                again = None
                # a finite set with a definition set: both are definition sets
                if m[1] == 'Set' and n[1] == 'Dset' and self.leq(m[2][0], n[2][0]) and word in SET_WORDS: again = (b, self.fit(x, a, b)), (b, y)
                # is a number an element of a finite set of another number class: a statement about its elements
                elif label == 'hum:member' and n[1] == 'Set' and self.domain(a) is not None and self.leq(n[2][0], a) and not self.leq(a, n[2][0]):
                    again = (a, x), (K('Cls', a), self.fit(y, b, K('Cls', a)))
                # a finite set with { 1, 2 }, which has no declared class: both are finite sets
                elif word in SET_WORDS and m[1] == 'Cls' and n[1] == 'Set': again = (b, self.fit(x, a, b)), (b, y)
                elif word in SET_WORDS and m[1] == 'Set' and n[1] == 'Cls': again = (a, x), (a, self.fit(y, b, a))
                if again is not None and again[0][1] is not None and again[1][1] is not None: return self.resolve_app(head, list(again), label)
        cands, self.why = [], None
        entries = [(n, e, implicit(e)) for n, e in self.entries_for(head)]
        # the declarations that hold for every class with a record are tried when no other one accepts the arguments, and then a finite set or
        # a mapping is taken for the element of a larger class
        for general, self.widen in ((False, False), (True, False), (False, True), (True, True)):
            for name, e, (recs, rest) in entries:
                if bool(recs) != general: continue
                r = self.try_apply(e, args, want)
                if r is not None: cands.append((name, rest, r))
            if cands: break
        self.widen = False
        if not cands and args and is_record_class(args[0][0]):   # the records are given explicitly
            for name, e, _ in entries:
                r = self.apply_with([], e, args, {})
                if r is not None: cands.append((name, e, r))
        # a declaration that takes all its arguments goes before one that waits for more
        full = [c for c in cands if self.norm(c[2][0])[:2] != ('K', ARROW)]
        cands = full or cands
        if not cands:
            if self.why is not None: raise ClassError(self.why)
            shown = ', '.join(f"{n} ∶ {show_type(e)}" for n, e, _ in entries)
            got = ', '.join(show_type(a[0]) for a in args)
            raise ClassError(f"no declaration of {spoken(label)} accepts ({got});  candidates: {shown}")
        mn = min(c[2][2] for c in cands)
        cands = [c for c in cands if c[2][2] == mn]
        # among the declarations for every class with a record the first of the doc 2 row is taken:  A * B  of square matrices is the ring's
        if len(cands) > 1 and all(any(n == c[0] and recs for n, _, (recs, _) in entries) for c in cands): cands = cands[:1]
        def more_specific(c1, c2):
            p1, _ = chain(c1[1]); p2, _ = chain(c2[1])
            n = min(len(args), len(p1), len(p2))
            return all(self.leq(x, y) for x, y in zip(p1[:n], p2[:n]))
        best = [c for c in cands if all(more_specific(c, d) for d in cands)]
        if len(best) != 1 and len({(c[0], str(c[2][0])) for c in best or cands}) != 1:
            shown = '; '.join(f"{c[0]} ∶ {show_type(c[1])}" for c in cands)
            raise ClassError(f"ambiguous use of {spoken(label)}: {shown}")
        c = (best or cands)[0]
        return c[0], c[2][0], c[2][1]

    def directed_args(self, loc, h, raw, got, want):
        """the arguments of h with their classes.  An argument whose class it does not determine itself (zmod(3), []) gets the one that the
        declaration of h expects, given the class of the result and those of the other arguments.  got: (class, term) or None for each"""
        try: entries = self.entries_for(h)
        except ClassError: return None
        for _, entry in entries:
            rest = implicit(entry)[1]
            ps, S = chain(rest)[0], {}
            r = result_after(rest, len(raw))
            if want is not None and r is not None and not self.match(r, want, S, 'eq'): continue
            if len(ps) < len(raw): continue
            known = []                      # the arguments that determine their class and fit, then the others
            for g, p in zip(got, ps):
                S1 = dict(S)
                ok = g is not None and self.match(p, g[0], S1, 'pos')
                if ok: S = S1
                known.append(g if ok else None)
            if None not in known: continue
            out = []
            for k, p, a in zip(known, ps, raw):
                c = subst(p, S)
                if k is None:
                    if not bound_vars(p, S) or has_empty(c): break
                    try: k = self.synth(a, loc, c)
                    except ClassError: break
                out.append(k)
            if len(out) == len(raw): return out
        # the result may still go through a coercion:  z == zmod(3)  is a truth value, declared to be a statement
        return None if want is None else self.directed_args(loc, h, raw, got, None)

    def quantified_set(self, loc, universal, x, body, S):
        """forall x in S . φ, exists x in S . φ over a set S of numbers: a statement when S is not written out, or when a symbol occurs; None otherwise.
        Without a parameter the evaluation of the quantifier helps to decide it"""
        c, st = self.synth(S, loc)
        n = self.norm(c)
        if n[0] == 'K' and n[1] == '𝔏' and self.domain(n[2][0]) is not None and self.symbolic(st, loc):      # the set of the elements of a list
            return self.quantified_set(loc, universal, x, body, A('hum:enum', S))
        known = lambda d: self.domain(d) is not None or self.datum(d)
        # a finite set or a definition set: a statement when a symbol occurs in it or in the condition, else a verdict (lib/finset.imo)
        guarded = n[0] == 'K' and n[1] in ('Set', 'Dset') and known(n[2][0])
        if not (self.is_set(c) or guarded) or not known(n[2][0]): return None
        D = x[1] if x[1] is not None else n[2][0]
        if not known(D): return None
        written = st[0] == 'quote' and st[1][0] == 'app' and st[1][1][0] == 'var' and st[1][1][1] in ENUM
        lam = lambda b: ('lam', [(x[0], D)], b)
        symbolic = self.symbolic(st, loc) or self.symbolic(self.synth(lam(body), loc)[1], loc)
        if (written or guarded) and not symbolic: return None
        statement = self.over_set(loc, universal, x[0], D, S, body)
        if symbolic: return statement
        verdict = self.synth(lam(A('asⱽ', body)), loc)
        try: name, _, new = self.resolve_app('∀ᶜ' if universal else '∃ᶜ', [verdict, (c, st)], '')
        except ClassError: return statement
        return PROP, A('refineᶜ', statement[1], ('app', V(name), new))

    def quantified(self, t, loc):
        """the arguments of a quantifier  (Q (x ↦ φ) S …): the binder takes its class from the set S"""
        rest = [self.synth(a, loc) for a in t[2][1:]]
        s = self.norm(rest[0][0])
        listed = s[0] == 'K' and s[1] == '𝔏'
        (n, c), b = t[2][0][1][0], t[2][0][2]
        lam = ('lam', [(n, c if c is not None else self.member_class(s))], b if listed else A('asⱽ', b))
        return [self.synth(lam, loc)] + rest

    def synth(self, t, loc, want=None):
        """(the class of the raw term t, the checked term).  want: the class that it is declared to have, if that is known: it fixes the class
        of a result like zmod(7), whose arguments do not determine it.
        An application whose arguments do not determine their classes asks for them again with the class it expects; without the memo the
        work would double with every level of nesting.  A memo entry holds t and loc, so that their identities stay theirs."""
        if self.memo is None or t[0] not in ('app', 'lam'): return self.infer(t, loc, want)
        key = (id(t), id(loc), want)
        known = self.memo.get(key)
        if known is None:
            try: known = (t, loc, self.infer(t, loc, want), None)
            except ClassError as e: known = (t, loc, None, e.args)
            self.memo[key] = known
        if known[2] is None: raise ClassError(*known[3])
        return known[2]

    def infer(self, t, loc, want):
        tag = t[0]
        if tag == 'num': return num_class(t[1]), t
        if tag == 'chr': return K('𝕮'), t
        if tag == 'str': return K('𝕊'), t
        if tag == 'var':
            n = t[1]
            if n in loc: return loc[n], t
            ents = self.entries_for(n)
            if len(ents) != 1:
                raise ClassError(f"{n} is overloaded ({len(ents)} declarations): use it applied to arguments")
            name, e = ents[0]
            recs, rest = implicit(e)
            if any(has_var(c) for c in recs):
                S = {}
                if want is not None and self.match(rest, want, S, 'eq'):
                    try: return subst(rest, S, flex=True), ('app', V(name), [self.instance(subst(c, S, True)) for c in recs])
                    except ClassError: pass
                raise ClassError(f"{n} depends on the class of its argument: write it applied, (x ∶ class ↦ ({n} x))")
            if recs: return subst(rest, {}, flex=True), ('app', V(name), [self.instance(c) for c in recs])
            if name in self.free and self.is_prop(e): return PROP, ('quote', ('var', name), {})      # a free statement
            return subst(e, {}, flex=True), ('var', name)
        if tag == 'embed':                                   # what elaborate leaves of [{…}] φ
            c, body = self.synth(t[2], loc)
            if self.norm(c) not in (PROP, K('𝔹'), K('Verdict')) and not self.is_set(c):
                raise ClassError(f"an embedded declaration stands in front of a statement or a set, not of a term of class {show_type(c)}")
            return c, body
        if tag == 'asc':
            self.wf(t[2])
            if t[1] == V('𝔎'): return K('𝔎', t[2]), self.record(t[2])      # (𝔎 ∶ C): the record of the class C itself
            got, term = self.synth(t[1], loc, t[2])
            if self.norm(got) == K(FREE) and self.norm(t[2]) != K(FREE):   # a cast: the code of a free value is read through the class (docs/spec Definition 7.3 (1))
                return t[2], A('castᴷ', self.record(t[2]), term)
            fixed = self.fit(term, got, t[2])
            if fixed is not None: return t[2], fixed
            raise ClassError(f"ascription: a term of class {show_type(got)} is not in {show_type(t[2])}")
        if tag == 'lam':
            loc2 = dict(loc); ps = []
            for n, ty in t[1]:
                if ty is None: raise ClassError(f"binder {n} has no class: write ({n} ∶ class ↦ …)")
                self.wf(ty); loc2[n] = ty; ps.append(ty)
            rt, body = self.synth(t[2], loc2)
            return mk_chain(ps, rt), ('lam', t[1], body)
        if tag == 'quote': return PROP, t
        if tag == 'app':
            f = t[1]
            h = f[1] if f[0] == 'var' and f[1] not in loc else None         # the head, a symbol
            if h == 'nat_gd' and len(t[2]) == 4: return K('𝔔'), t           # a row of the table of a statement (pymo/quote.py), in a translated program: checked before
            if h in ENUM + ('hum:enum',):
                got = self.enumeration(t, loc, want)
                if got is not None: return got
            if h in QUANT and len(t[2]) >= 2 and t[2][0][0] == 'lam' and len(t[2][0][1]) == 1:
                if h in ('hum:forall', 'hum:exists') and len(t[2]) == 2:
                    got = self.quantified_set(loc, h == 'hum:forall', t[2][0][1][0], t[2][0][2], t[2][1])
                    if got is not None: return got
                args = self.quantified(t, loc)
            else: args = self.arguments(t, loc, h, want)
            if f[0] == 'var':
                m = self.mapping(loc, f[1])
                if m is not None: return self.apply_map(m[0], m[1], f, args)
            if h is not None:
                if h == 'hum:if' and len(args) == 3:                  # the branches are truth values, verdicts or statements: the least class of them all
                    cs = {self.norm(c) for c, _ in args[1:]}
                    if len(cs) == 2 and cs <= {PROP, K('Verdict'), K('𝔹')}:
                        kind = PROP if PROP in cs else K('Verdict')
                        args = args[:1] + [(kind, self.fit(x, c, kind)) for c, x in args[1:]]
                if h in ('hum:==', 'hum:/=') and len(args) == 2:      # two statements are equal when they have the same truth value: their definitions are transparent
                    cs = [self.norm(c) for c, _ in args]
                    if PROP in cs and K('Verdict') in cs:                 # a statement and a verdict, which may be undetermined: is it that one of the three
                        sides = [x if c == PROP else self.fit(x, c, K('Verdict')) for c, x in args]
                        return PROP, ('quote', A('≐ⱽ' if h == 'hum:==' else '≠ⱽ', self.record(K('Verdict')), *sides), dict(loc))
                    if PROP in cs and all(c in (PROP, K('𝔹')) for c in cs):
                        got = self.statement(*self.resolve_app('hum:iff', args, 'hum:iff'), loc)
                        return got if h == 'hum:==' else self.statement(*self.resolve_app('hum:prefix not', [got], 'hum:prefix not'), loc)
                    if K('Verdict') in cs and all(c in (K('𝔹'), K('Verdict')) for c in cs):      # two verdicts are equal when they are the same of the three
                        new = [self.record(K('Verdict'))] + [self.fit(x, c, K('Verdict')) for c, x in args]
                        return self.statement('≐ⱽ' if h == 'hum:==' else '≠ⱽ', K('Verdict'), new, loc)
                # an operation on a set of numbers and a symbol is a statement, or a set that depends on the symbol
                if (any(self.is_set(c) and (self.norm(c)[2][0] == BOTTOM or self.domain(self.norm(c)[2][0]) is not None) for c, _ in args)
                        and any(self.symbolic(x, loc) for _, x in args)):
                    joined = self.join_sets(h, args)
                    if joined is not None:
                        try: name, rt, new = self.resolve_app(h, joined, h)
                        except ClassError: pass
                        else: return self.statement(name, rt, new, loc)
                try:
                    try: name, rt, new = self.resolve_app(h, args, h, want)
                    except ClassError:
                        joined = self.join_sets(h, args)
                        if joined is None: raise
                        name, rt, new = self.resolve_app(h, joined, h)
                except ClassError as e:
                    if h in ('setb', 'hum:setb') and len(args) == 2:
                        raise ClassError(f"the condition of a set is a statement, not a term of class {show_type(args[1][0])}")
                    joined = self.join_list(t, loc)              # [a statement, false, …]: a list literal whose elements meet in Ω
                    if joined is None: raise ClassError(str(e) + entry_hint(t[2]))
                    return joined
                return self.statement(name, rt, new, loc)
            ft, fterm = self.synth(f, loc)
            m = self.norm(ft)
            if m[0] == 'K' and m[1] == 'Map': return self.apply_map(m[2][0], m[2][1], fterm, args)
            r = self.try_apply(ft, args)
            if r is None:
                raise ClassError(f"cannot apply a function of class {show_type(ft)} to ({', '.join(show_type(a[0]) for a in args)})")
            return r[0], ('app', fterm, r[1])
        raise ClassError(f"bad term {t}")

    def arguments(self, t, loc, h, want):
        """the arguments of an application with their classes; the class that the result is declared to have goes down to the arguments,
        when they do not give it themselves"""
        got, first = [], None
        for a in t[2]:
            try: got.append(self.synth(a, loc))
            except ClassError as e: got.append(None); first = first or e
        undetermined = first is not None
        if not undetermined and want is not None and h is not None:
            try:
                _, rt, new = self.resolve_app(h, got, h, want)
                undetermined = self.fit(('app', V(h), new), rt, want) is None
            except ClassError: undetermined = True
        if undetermined and h is not None:
            args = self.directed_args(loc, h, t[2], got, want)
            if args is not None: return args
        if first is not None: raise ClassError(str(first) + entry_hint([t]))
        return got

    def statement(self, name, rt, new, loc):
        """the checked application (name new…) of class rt — marked as a quoted statement (class Ω) when it is one"""
        if name == 'setbᴰ':                                  # the statement about the symbol is written as a code, with the variables around the set-builder
            return rt, ('app', V(name), new[:-1] + [new[-1] if new[-1][0] == 'quote' else ('quote', new[-1], dict(loc))])
        if name in QUANTIFY:
            if not (new[0][0] == 'var' and new[0][1] in self.free and new[0][1] not in loc):
                raise ClassError("a quantifier binds a symbol:  forall x in <Class> . statement")
            return rt, ('quote', ('app', ('var', name), new), dict(loc))
        if name in ENUM: name = self.enum_name(rt)
        app = ('app', ('var', name), new)
        bound = frozenset(loc)
        if name in SETS or (self.is_set(rt) and name in self.program):       # a set is its code, simplified as a statement is
            if name == 'setb' and not (new[0][0] == 'var' and new[0][1] in self.free and new[0][1] not in loc):
                raise ClassError("the first part of a set-builder is a symbol:  { x in <Class> | statement }")
            if self.is_set(rt) and self.norm(rt)[2][0] != BOTTOM: self.check_domain(self.norm(rt)[2][0], 'a set has its elements in')
            return rt, ('quote', app, dict(loc))
        r = self.norm(rt)
        if name in ('label_cls', 'dom_cls') and len(new) >= 4:       # the label of a set of numbers: its guard is the statement  ξ ∈ S
            c = self.class_of(new[2], loc)
            x, d = 'ξ′', None if c is None else self.set_elem(c)
            member = ('quote', A('∈ᶜ', V(x), new[2]), {**loc, x: d if d is not None else BOTTOM})
            return rt, A('label_in' if name == 'label_cls' else 'dom_in', *new[:2], ('lam', [(x, d)], A('truthⱽ', member)), *new[2:])
        if r in (PROP, K('𝔹'), K('Verdict')) and name in self.states and name not in loc and self.of_reals(name):
            return PROP, ('quote', app, dict(loc))           # a statement about its real arguments is read, not evaluated: their names decide less than their terms
        if name in REL_R and len(new) == 2:                  # a relation on ℝ[i] is decided by logic, from the definitions
            return PROP, ('quote', app, dict(loc))
        if name in CONN_O and self.is_prop(rt):              # a connective with a statement operand: one statement, simplified together
            return PROP, ('quote', app, dict(loc))
        # a statement with a parameter where a truth value or a verdict is expected has none: the application is a statement too
        coerced = lambda a: a[0] == 'app' and (a[1][0] == 'var' and a[1][1] in ('truthⱽ', 'decide', 'decideⱽ') or any(map(coerced, a[2])))
        if (r == PROP or r == K('𝔹')) and any(self.mentions(a, bound) or ((conditional(a) or coerced(a)) and self.symbolic(a, loc)) for a in new):
            return PROP, ('quote', app, dict(loc))           # about a free parameter: a statement, not a computation (x == 1, p(x), …)
        if r == K('Verdict') and name not in ('asⱽ', 'truthⱽ') and any(self.symbolic(a, loc) for a in new):
            return PROP, ('quote', app, dict(loc))
        return rt, app

    def common(self, els, make):
        """one class D that all the parts (class of its elements, class, term) of a set term fit: (D, the terms made to fit), or None.  The candidates
        are the classes of the parts, in their order, and the least class that contains them all; make(D, whole) is the class a part shall have"""
        ds = []
        for d, _, _ in els:
            if d != BOTTOM and d not in ds: ds.append(d)
        truth = (PROP, K('Verdict'), K('𝔹'))                       # a truth value is a verdict, a verdict no truth value;  Set ⊥, the class of {}, is every class of sets
        ds.sort(key=lambda d: truth.index(d) if d in truth else 1000 - class_size(d) if is_open(d) else 0)
        j = ds[0] if ds else None
        for d in ds[1:]: j = j and self.join(j, d)
        for D in ds + ([j] if j else []):
            new = [self.fit(x, c, make(D, c)) for _, c, x in els]
            if None not in new: return D, new
        return None

    def join_sets(self, head, args):
        """the arguments of an operation on sets (α ∈ S, S ∪ T, …) made to have one class of elements, those of a function with one declaration
        made to fit its classes; None when no argument is a set, or that is not possible"""
        if not any(self.is_set(c) for c, _ in args): return None
        ents = self.entries_for(head)
        if not any(n in SETS for n, _ in ents):
            ps = chain(ents[0][1])[0][:len(args)]
            if len(ents) != 1 or len(ps) != len(args) or any(has_var(p) for p in ps): return None
            new = [(p, self.fit(x, c, p)) for p, (c, x) in zip(ps, args)]
            return None if any(x is None for _, x in new) else new
        r = self.common([(self.norm(c)[2][0] if self.is_set(c) else self.norm(c), c, x) for c, x in args],
                        lambda D, c: K('Cls', D) if self.is_set(c) else D)
        return None if r is None else [(K('Cls', r[0]) if self.is_set(c) else r[0], x) for (c, _), x in zip(args, r[1])]

    def enumeration(self, t, loc, want=None):
        """{ a, b, … } whose elements meet in one class; None for a list that is not written out"""
        items, tail = [], t[2][0]
        while tail[0] == 'app' and tail[1][0] == 'var' and tail[1][1] in ('∷', 'hum:cons') and tail[1][1] not in loc and len(tail[2]) == 2:
            try: c, x = self.synth(tail[2][0], loc)
            except ClassError:
                d = None if want is None else self.member_class(want)
                if d is None: raise
                c, x = self.synth(tail[2][0], loc, d)
            d = self.set_elem(c)
            if d is not None:                                # the elements of a set of sets are finite sets
                y = self.fit(x, c, K('Set', d))
                if y is None: raise ClassError(f"an element of a set is a finite set, not {show_type(c)}")
                c, x = K('Set', d), y
            items.append((c, x)); tail = tail[2][1]
        if not items or tail not in (('var', '⊘'), ('var', 'hum:nil')): return None
        d = None if want is None else self.member_class(want)     # the elements of a set of a declared class of codes:  {true} in Cls(Verdict)
        new = [self.fit(x, c, d) for c, x in items] if d is not None and self.guarded(d) and not has_var(d) else [None]
        r = (d, new) if None not in new else self.common([(self.norm(c), c, x) for c, x in items], lambda D, c: D)
        if r is None: raise ClassError(f"the elements of a set have one class, not {', '.join(show_type(c) for c, _ in items)}")
        out = ('var', '⊘')
        for x in reversed(r[1]): out = ('app', ('var', '∷'), [x, out])
        if self.guarded(r[0]): return K('Set', r[0]), A('to_set', self.record(r[0]), out)      # a finite set over a class of codes is a value of Set
        return self.statement('enum', K('Cls', r[0]), [out], loc)

    def join_list(self, t, loc):
        """a cons chain (a list literal) whose elements are truth values, verdicts and statements is a list of statements, or of verdicts
        when no statement is among them; one whose elements are sets is a list of sets with one class of elements.  None when neither is the case."""
        items, tail = [], t
        while tail[0] == 'app' and tail[1][0] == 'var' and tail[1][1] in ('∷', 'hum:cons') and tail[1][1] not in loc and len(tail[2]) == 2:
            items.append(tail[2][0]); tail = tail[2][1]
        if not items or '∷' not in self.sigs: return None
        el = [self.synth(x, loc) for x in items]
        tc, tt = self.synth(tail, loc)
        if tt == ('var', '⊘') and all(self.is_set(c) for c, _ in el):
            r = self.common([(self.norm(c)[2][0], c, x) for c, x in el], lambda D, c: K('Cls', D))
            if r is None: return None
            for x in reversed(r[1]): tt = ('app', ('var', '∷'), [x, tt])
            return K('𝔏', K('Cls', r[0])), tt
        doms = [self.domain(c) for c, _ in el]
        if tt == ('var', '⊘') and None not in doms and min(doms) <= 1:      # numbers with a real or complex one among them: their class is ℝ or ℂ
            for d in (K('ℝ'), K('ℝ[i]')):
                new = [self.fit(x, c, d) for c, x in el]
                if None in new: continue
                for x in reversed(new): tt = A('∷', x, tt)
                return K('𝔏', d), tt
            return None
        cs = [self.norm(c) for c, _ in el] + [self.norm(tc)[2][0] if self.norm(tc)[:2] == ('K', '𝔏') else None]
        kind = PROP if PROP in cs else K('Verdict')                          # truth values, verdicts and statements: the least class of them all
        if kind not in cs or not self.leq(tc, K('𝔏', kind)): return None
        out = tt
        for c, x in reversed(el):
            x = self.fit(x, c, kind)
            if x is None: return None
            out = ('app', ('var', '∷'), [x, out])
        return K('𝔏', kind), out

    def free_truth(self, term, got):
        """a symbol whose values are truth values or verdicts: by itself it is a statement"""
        return term[0] == 'var' and term[1] in self.free and term[1] not in self.binders and self.norm(got) in (K('𝔹'), K('Verdict'))

    def fit(self, term, got, want):
        """term (of class got) made to fit the class want: as it is, through one coercion, element by element for a list or pair
        literal, or — for a λ — by fitting its body.  None when it does not fit."""
        if self.is_prop(want) and self.free_truth(term, got): return ('quote', term, {})
        if is_open(got) and term[0] == 'app' and term[1] in (V('to_set'), V('∷')) and len(term[2]) == 2 and not has_var(want):
            g, w = self.norm(got), self.norm(want)                # {} has every class of sets: a set, or a list, with an empty set in it gets the class that is wanted
            if g[0] == w[0] == 'K' and g[1] == w[1] and g[1] in ('Set', '𝔏') and (term[1] == V('∷')) == (g[1] == '𝔏'):
                a, b = term[2]
                if g[1] == '𝔏': new = [self.fit(a, g[2][0], w[2][0]), self.fit(b, got, want)]
                else: new = [self.record(w[2][0]), self.fit(b, L(g[2][0]), L(w[2][0]))]
                return None if None in new else ('app', term[1], new)
        if self.leq(got, want): return term
        if self.norm(want)[:2] == ('K', CODED) and self.norm(got)[:2] == ('K', 'Cls'): return term      # the main of a translated program: the code of a set term
        if term[0] == 'app' and term[1] == ('var', 'propⱽ') and self.leq(K('Verdict'), want): return term[2][0]       # a verdict, not its statement
        fixed = None
        for c in self.coercions:
            for ce in self.sigs[c]:
                cps, cr = chain(ce)
                if len(cps) == 1 and self.leq(got, cps[0]) and self.leq(cr, want) and not (c == 'decideⱽ' and self.free_truth(term, got)):
                    fixed = ('app', ('var', c), [term])
        if fixed is not None: return fixed
        g, w = self.norm(got), self.norm(want)
        if term[0] == 'quote' and self.is_set(g) and self.is_set(w) and term[1][1][1] in SETS - {'setb'}:       # {a, b, …}: each element made to fit
            f = term[1][1][1]
            to = lambda c: K('𝔏', c[2][0]) if f in ENUM else c
            xs = [self.fit(x, to(g), to(w)) for x in term[1][2]]
            return None if None in xs else ('quote', ('app', ('var', self.enum_name(w) if f in ENUM else f), xs), term[2])
        if g[0] == 'K' and w[0] == 'K':
            try: x = self.convert_set(term, g, w)
            except ClassError: x = None                    # a class without a record
            if x is not None: return x
        if term == ('var', '⊘') and w[0] == 'K' and w[1] == '𝔏': return term
        if term[0] == 'app' and term[1][0] == 'var' and len(term[2]) == 2 and g[0] == 'K' and w[0] == 'K' and g[1] == w[1]:
            if term[1][1] == '∷' and g[1] == '𝔏':             # [a, b, …] — each element made to fit
                h, t = self.fit(term[2][0], g[2][0], w[2][0]), self.fit(term[2][1], got, want)
                if h is not None and t is not None: return ('app', ('var', '∷'), [h, t])
            if term[1][1] == '⊗' and g[1] == '𝔓':             # pair(a, b)
                x, y = self.fit(term[2][0], g[2][0], w[2][0]), self.fit(term[2][1], g[2][1], w[2][1])
                if x is not None and y is not None: return ('app', ('var', '⊗'), [x, y])
        if term[0] == 'lam':
            n = len(term[1])
            pg, rg = chain(g); pw, rw = chain(w)
            if len(pg) >= n and len(pw) >= n and all(self.leq(b, a) for a, b in zip(pg[:n], pw[:n])):
                body = self.fit(term[2], mk_chain(pg[n:], rg), mk_chain(pw[n:], rw))
                if body is not None: return ('lam', term[1], body)
        return None

    def convert_set(self, term, g, w):
        """a set or a mapping of class g made to fit the class w, or None when that is not possible here"""
        gn, ga, wn, wa = g[1], g[2], w[1], w[2]
        if gn == 'Cls':                                      # from a set over a number class to a finite set (the bridge of docs/spec Proposition 8.5)
            d = ga[0]
            listed = term[0] == 'quote' and term[1][0] == 'app' and term[1][1][0] == 'var' and term[1][1][1] in ENUM
            items = term[1][2][0] if listed else None
            if items == V('⊘') and wn == 'HF': return A('hf_of', self.record(K('Set', K('𝟏'))), A('to_set', self.record(K('𝟏')), items))
            if items == V('⊘') and wn == 'Set': return A('to_set', self.record(K('𝟏') if has_var(wa[0]) else wa[0]), items)
            if wn == 'Set':
                rec = self.record(wa[0])
                if items is not None:
                    xs = self.fit(items, L(d), L(wa[0]))
                    if xs is not None: return A('to_set', rec, xs)
                if self.leq(d, wa[0]) or self.leq(wa[0], d): return A('cls_finite', rec, term)
            if wn == 'Dset' and self.leq(wa[0], d): return A('cls_dset', self.record(wa[0]), term)
        if gn == 'Set' and wn == 'Set':                      # each element converted: { a, b } over a smaller class, written out or not
            if term[0] == 'app' and term[1] == V('to_set') and len(term[2]) == 2:
                ys = self.fit(term[2][1], L(ga[0]), L(wa[0]))
                if ys is not None: return A('to_set', self.record(wa[0]), ys)
            if ga[0] == BOTTOM: return term
            if self.leq(ga[0], wa[0]): return A('convˢ', self.record(ga[0]), self.record(wa[0]), term)
        if gn == 'Map' and wn == 'Map' and self.leq(ga[0], wa[0]) and self.leq(ga[1], wa[1]):
            return A('convᴹ', *[self.record(c) for c in ga + wa], term)
        if gn == 'Set':
            if wn == 'HF' and self.pure_set(g): return A('hf_of', self.record(g), term)
            if wn == 'Dset' and self.leq(ga[0], wa[0]): return A('set_enum', self.record(wa[0]), term)
            if wn == 'Cls' and self.leq(ga[0], wa[0]): return A('cls_enum', self.record(ga[0]), term)
        return None

    def settle_taint(self, defs):
        """after checking: which program symbols need the value of a free parameter (the least fixed point over their checked bodies)"""
        self.taint = {n: False for n, _, _ in defs if n not in self.free}
        defs = [d for d in defs if d[0] not in self.free]
        changed = True
        while changed:
            changed = False
            for n, ps, body in defs:
                if not self.taint[n] and self.mentions(body, frozenset(ps)):
                    self.taint[n] = True; changed = True

    # ------------------------------------------------------------ statements
    def check_statement(self, st, trusted):
        if st[0] == 'def' and not trusted and st[1] in self.refused: return st      # the error of its declaration is reported
        try: return self.check_one(st, trusted)
        except ClassError:
            if st[0] == 'decl' and st[1] not in self.sigs: self.refused.add(st[1])
            raise

    def check_one(self, st, trusted):
        kind = st[0]
        if kind == 'decl':
            if not trusted and any('₀' <= c <= '₉' for c in st[1]): self.digits.setdefault(st[1], ''.join(map(ascii_digit, st[1])))     # z₁ is z1
            if not trusted and has_label(st[2]):
                name, c = st[1], st[2]
                plain = self.settle(c, {})
                self.labelled[name] = c
                if name in self.program: self.program[name] = (plain, self.program[name][1])
                stated = ('decl', name, plain)
                if name in self.free and label_set(c) is not None:
                    s = self.set_of_label(c, {})[1]; self.ground_label(name, s)
                    stated = ('decl', name, label_class(pp_term(s), s)); self.guards[name] = (show_type(c), s)
                self.declare(name, plain); self.declared(name, plain, trusted)
                return stated
            self.declare(st[1], st[2])
            self.declared(st[1], st[2], trusted)
            return st
        if kind == 'fact':
            self.fact(st[1]); return st
        return self.definition(st, trusted)

    def declared(self, name, c, trusted):
        """what a declaration of the program needs"""
        if trusted: return
        if name in self.undefined:
            h = self.human(name)
            raise ClassError(f'{name} is declared and never defined; every declaration needs a definition:  sym "{h}"  makes it a free '
                               f'parameter, unknown "{h}" a placeholder')
        if name in self.free:
            if self.program.get(name, (None, 1))[1] > 1: return              # its second definition reports  name occupied
            if len(self.sigs.get(name, [])) > 1: raise ClassError(f"{name} is a free parameter, and a free parameter has one class")
            self.free[name] = self.check_symbol(c)

    def definition(self, st, trusted):
        name, params, body = st[1], st[2], st[3]
        if self.unchecked and not trusted and name not in self.free:
            self.defined.add(name); return st
        if name in self.defined:
            if name in self.free: raise ClassError(f"name occupied: {name} is a free parameter of the project, or already defined, and is defined again")
            raise ClassError(f"{self.human(name)} is defined twice")
        if name not in self.sigs:
            raise ClassError(f"{name} is defined before it is declared:  write  {name} ∶ <class>  first")
        self.defined.add(name)
        if trusted: return st
        if name in self.free and applied_to(body, 'sym') is not None:      # x ≔ (sym "x"): x is bound to the symbol σ(x, its class)
            lit = str_literal(applied_to(body, 'sym'))
            if params and self.free[name] is not None: raise ClassError(f"{name} is a free parameter, and a free parameter takes no parameters")
            if lit is None or not self.names(name, lit): raise ClassError(self.mismatch(name, 'sym'))
            return ('def', name, [], ('app', ('var', 'sym'), [('str', lit)]))
        if name in self.labelled: params, body = self.with_labels(self.labelled[name], params, body)
        self.local_names = set()
        self.binders = set(params) | bound_in(body)
        self.locals = dict(zip(params, chain(self.sigs[name][0])[0])) if len(self.sigs[name]) == 1 else {}
        try: body = self.elaborate(body, {p: None for p in params})
        finally: self.locals = {}
        out = None
        for entry in self.sigs[name]:
            recs, rest = implicit(entry)
            self.records = [(self.norm(c), f'{c[1]}‹{show_type(c[2][0])}›') for c in recs]
            ps, r = chain(rest)
            written = [n for _, n in self.records]
            if written and params[:len(written)] == written: params = params[len(written):]      # a translated program writes them
            else: written = []
            if len(params) > len(ps):
                raise ClassError(f"{name} has {len(params)} parameters but its class {show_type(entry)} has only {len(ps)}")
            loc = {p: ps[i] for i, p in enumerate(params)}
            loc.update(zip(written, recs))
            self.local_names = set(loc)
            want = mk_chain(ps[len(params):], r)
            if name == 'main' and self.system is not None and self.system[1]:      # the value of a statement under a formal theory is a statement about its models
                if self.is_prop(want): raise ClassError(f"main: {self.system[0]} is a formal system, so the class of the result is {show_type(K('Rel', PROP))}, not {show_type(want)}")
                if self.norm(want) == K('Rel', PROP): want = PROP
            try:
                while True:
                    self.memo, self.pending = {}, []
                    try:
                        got, newbody = self.synth(body, loc, want)
                        fixed = self.fit(newbody, got, want)  # as it is, or through one coercion on the result
                    except ClassError:
                        if not self.pending: raise
                    if not self.pending: break
                    for x, D in self.pending: self.symbol(x, D, True)      # the binders that its quantifiers over sets need: read it again
            finally: names, self.records, self.memo = [n for _, n in self.records], [], None
            if fixed is None:
                if self.norm(got) == PARAM and self.symbol_domain(want) is not None: raise ClassError(self.mismatch(name, 'sym'))
                raise ClassError(f"{name}: the body has class {show_type(got)} but {show_type(want)} was declared")
            if name == 'main' and self.norm(want) == K('Verdict') and self.free_truth(newbody, got): fixed = A('truthⱽ', ('quote', newbody, {}))      # docs/spec Definition 13.3
            newbody = fixed
            if out is None:
                out = ('def', name, names + list(params), newbody)
                self.taint[name] = self.mentions(newbody, frozenset(params))    # its value needs the value of a free parameter
                if not has_name(newbody, name) and self.states_in(newbody): self.states.add(name)
                self.placeholders(name, newbody)
        return out

    def mismatch(self, name, f):
        return f"name mismatch: {f} takes the literal of the name that is declared:  {f} \"{self.human(base_name(name))}\""

    def placeholders(self, name, t):
        """every use of `unknown` in the definition of `name` names it by its literal"""
        if t == ('var', 'unknown'): raise ClassError(self.mismatch(name, 'unknown'))
        if t[0] == 'app':
            a = applied_to(t, 'unknown')
            if a is not None:
                lit = str_literal(a)
                if lit is None or not self.names(name, lit): raise ClassError(self.mismatch(name, 'unknown'))
                return
            self.placeholders(name, t[1])
            for x in t[2]: self.placeholders(name, x)
        elif t[0] == 'lam': self.placeholders(name, t[2])
        elif t[0] == 'quote': self.placeholders(name, t[1])

    local_names = frozenset()
