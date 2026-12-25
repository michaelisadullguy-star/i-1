r"""
hum.py -- the HUMAN notation of i-1 and doc 2.

doc 2 line   <hum symbol> := <rhs> | <rhs> | ...  ; <role>          (⍝ starts a comment)
    rhs   a spec symbol, or a bin symbol (a numeral such as 11, or .B.)
    role  class | value | literal | infixl P | infixr P | infix P | prefix P
    several rhs  = an overload set; the checker picks one by the classes of the arguments.

human statements (one per logical line)
    name in Class := expr                      declaration + definition
    name in Class := sym "name"                a FREE PARAMETER of the project (docs/predicates.md §2): it occupies the name
    name in Class := unknown "name"            a PLACEHOLDER: the program compiles, demanding name fails with  name unknown
    name(x, y) in A -> B -> C := expr          parameters take their classes from the declaration
    A subseteq B                               fact (⊆ A B)
    data T(a, ...) = K(A, ...) | ... and ...   the class of the finite terms over the constructors (docs/spec Definition 14.3)
    class C from D := r                        the values of D with the representation r (Definition 7.6)
human terms
    1, 12, 3.25   "text"  'c'   ''   f(a, b)   a + b   a - b   -a   a * b   a / b   a == b   a >= b   e in Class   e in S
    x in Class |-> body                        lambda (binder classes are mandatory)
    {x in Class | statement}  {a, b}  {a |-> b}  sets and finite mappings;  forall x in S within b . statement
    ?x  !?x  !x                                forget the class, forget it with a fresh bit, assert that the bit is T
    f "text"                                   f("text"): a name in front of a string literal is applied to it
    [{(sym "x") in Class, ...}] statement      EMBEDDED declaration: x is a free parameter in this statement and nowhere else;
                                               an element without a class (sym "x") has the universal domain Code
classes
    \NN \ZZ \QQ \RR \Z \Q \R \CC \D  Bool Char String  List(A) Stream(A) Alg(A)  A -> B
"""
import re, sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from syntax import int_numeral_text, char_text, escaped, pp_term, text_term, label_class, label_set, label_text, CLASS_VARS, NO_CHAR
from base_b import val

CODE = ('K', 'Code', ())            # the universal domain (docs/spec, Definition 6.5)

# ------------------------------------------------------------------ doc 2
class Doc2:
    def __init__(self):
        self.entries = []          # dict(hum, rhs, role, prec)

    @classmethod
    def parse(cls, text):
        d = cls()
        for ln in text.split('\n'):
            ln = ln.strip()
            if not ln or ln.startswith('⍝'): continue
            ln = ln.split(' ⍝ ')[0]
            head, rest = ln.split(' := ', 1)
            rhs, _, role = rest.rpartition(' ; ')
            role = role.split()
            d.entries.append(dict(hum=head.strip(), rhs=[x.strip() for x in rhs.split(' | ')],
                                  role=role[0], prec=int(role[1]) if len(role) > 1 else None))
        return d

    def find(self, hum, roles):
        for e in self.entries:
            if e['hum'] == hum and e['role'] in roles: return e
        return None

    def overload_table(self):
        """key -> [spec symbols]  (bin-literal right-hand sides are handled by the reader, not listed here)"""
        t = {}
        for e in self.entries:
            if e['role'] in ('class', 'literal', 'syntax'): continue
            key = 'hum:prefix ' + e['hum'] if e['role'] == 'prefix' else 'hum:' + e['hum']
            t[key] = [x for x in e['rhs'] if not re.fullmatch(r'[01.]+', x)]
        return t

# ------------------------------------------------------------------ lexer
TOKEN = re.compile(r"""\s*(?:
    (?P<num>\d+(?:\.\d+)?)|
    (?P<str>"(?:[^"\\]|\\.)*")|
    (?P<chr>'(?:[^'\\]|\\.)*')|
    (?P<mac>\\[A-Za-z]+)|
    (?P<id>[A-Za-z_][A-Za-z_0-9]*)|
    (?P<op>\|->|/!=|:=|->|==|/=|!=|!\?|\?!|<=|>=|\+\+|\|\||[-+*/^(),\[\]{}|?!<>.=])
)""", re.X)

def unescape(s):
    """the characters of the body of a literal"""
    out, i = [], 0
    while i < len(s):
        if s[i] == '\\' and i + 1 < len(s): c, i = escaped(s, i + 1)
        else: c, i = s[i], i + 1
        out.append(c)
    return ''.join(out)

def lex_hum(line):
    pos, out = 0, []
    line = line.rstrip()
    while pos < len(line):
        m = TOKEN.match(line, pos)
        if not m or m.end() == pos: raise SyntaxError(f"human notation: cannot read {line[pos:pos+12]!r}")
        pos = m.end()
        k = m.lastgroup; v = m.group(k)
        if k == 'str': out.append(('STR', unescape(v[1:-1])))
        elif k == 'chr':
            u = unescape(v[1:-1])                             # '' is the empty character (docs/spec Definition 11.5)
            if len(u) > 1: raise SyntaxError(f"human notation: cannot read {line[m.start():m.start()+12]!r}")
            out.append(('CHR', ord(u) if u else NO_CHAR))
        elif k in ('id', 'mac'): out.append(('ID', v))
        elif k == 'num': out.append(('NUM', v))
        elif v == '?!': raise SyntaxError("human notation: ?! is reserved; the assertion of a forgotten value is written  !(?x)")
        else: out.append(('OP', v))
    return out

LITERAL_OR_MARK = re.compile(r"""("(?:[^"\\]|\\.)*"|'(?:[^'\\]|\\.)*')|(--)|([(\[{])|([)\]}])""")
def without_comment(ln):
    """a line up to its comment (`--` outside a literal), and the brackets that it opens less those that it closes"""
    depth = 0
    for m in LITERAL_OR_MARK.finditer(ln):
        if m.lastindex == 2: return ln[:m.start()], depth
        depth += (0, 0, 0, 1, -1)[m.lastindex]
    return ln, depth

def logical_lines(text):
    """a logical line ends at a newline outside parentheses; `--` starts a comment"""
    lines, cur, depth = [], '', 0
    for ln in text.split('\n'):
        ln, opened = without_comment(ln)
        cur += ' ' + ln
        depth += opened
        if depth <= 0:
            if cur.strip(): lines.append(cur.strip())
            cur, depth = '', 0
    if cur.strip(): lines.append(cur.strip())
    return lines

def show_tok(t): return t[1] if t[0] != 'CHR' else chr(t[1]) if t[1] != NO_CHAR else '\ufffd'

def source_text(ts):
    """the text of a run of tokens, as it is printed in a set-builder that is given by a guard"""
    out, tight = '', True                                     # tight: no blank in front of the next token
    for i, t in enumerate(ts):
        s = '"' + ''.join(char_text('"', ord(c)) for c in t[1]) + '"' if t[0] == 'STR' else pp_term(('chr', t[1])) if t[0] == 'CHR' else t[1]
        op = t[0] == 'OP'
        call = op and s == '(' and i > 0 and ts[i - 1][0] != 'OP'
        if not (tight or call or (op and s in (')', ']', '}', ',', '^'))): out += ' '
        out += s
        tight = op and s in ('(', '[', '{', '^', '?', '!', '!?')
    return out

# ------------------------------------------------------------------ static parameters of classes (docs/spec Definition 14.10)
# numbers, their sums, differences, products and powers, computed by the reader
STATIC = "a static parameter is a number or a list of numbers that are written out"

def static_sum(ts, i):
    neg = ts[i:i + 1] == [('OP', '-')]
    n, i = static_product(ts, i + neg)
    if neg: n = -n
    while i < len(ts) and ts[i] in (('OP', '+'), ('OP', '-')):
        m, j = static_product(ts, i + 1)
        n = n + m if ts[i][1] == '+' else n - m
        i = j
    return n, i

def static_product(ts, i):
    n, i = static_power(ts, i)
    while i < len(ts) and ts[i] == ('OP', '*'):
        m, i = static_power(ts, i + 1); n *= m
    return n, i

def static_power(ts, i):
    if i >= len(ts) or ts[i][0] != 'NUM' or '.' in ts[i][1]: raise SyntaxError(STATIC)
    n, i = int(ts[i][1]), i + 1
    if i < len(ts) and ts[i] == ('OP', '^'):
        k, i = static_power(ts, i + 1)
        if not k <= 100000: raise SyntaxError("the exponent in a static parameter is too large")
        n **= k
    return n, i

def numeral_value(s):
    """the natural number that a numeral of base i − 1 writes, if it is one"""
    re_, im = val([int(c) for c in reversed(s)])
    return re_ if im == 0 and re_ >= 0 else None

def list_code(ns):
    """the code of a list of integers: the blocks pf(w) of their codes, one after the other (docs/spec Definition 2.8)"""
    out = ''
    for n in ns:
        w = int_numeral_text(n); l = bin(len(w) + 1)[2:]
        out += '1' * (len(l) - 1) + '0' + l[1:] + w
    return out or '0'

def default_modulus(p, n):
    """the default modulus of GF(p, n): the first monic primitive polynomial of degree n in the order of the number Σ aⱼ pʲ of its
    coefficients (docs/spec Example 14.13 (iv))"""
    if p is None or p < 2 or n < 1 or n > 64 or p ** n > 10 ** 12:
        raise SyntaxError("GF(p, n) finds its modulus for a prime p and a degree n with p^n up to 10^12; else write the polynomial, lowest degree first")
    d = 2
    while d * d <= p:
        if p % d == 0: raise SyntaxError(f"GF({p}, {n}): {p} is not a prime")
        d += 1
    order, primes, d = p ** n - 1, [], 2
    m = order
    while d * d <= m:
        if m % d == 0:
            primes.append(d)
            while m % d == 0: m //= d
        d += 1
    if m > 1: primes.append(m)
    def mul(a, b, f):
        c = [0] * (2 * n - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b): c[i + j] = (c[i + j] + x * y) % p
        for k in range(2 * n - 2, n - 1, -1):
            for j in range(n): c[k - n + j] = (c[k - n + j] - c[k] * f[j]) % p
        return c[:n]
    one = [1] + [0] * (n - 1)
    for j in range(1, order + 1):
        f, q = [], j
        for _ in range(n): f.append(q % p); q //= p
        x = [-f[0] % p] if n == 1 else [int(k == 1) for k in range(n)]
        def power(e):
            r, b = one, x
            while e:
                if e & 1: r = mul(r, b, f)
                b = mul(b, b, f); e >>= 1
            return r
        if f[0] and power(order) == one and all(power(order // q) != one for q in primes): return f + [1]
    raise SyntaxError(f"GF({p}, {n}): no primitive polynomial was found")

# ------------------------------------------------------------------ parser
# the scope is the set of the names that a term is read under.  A name that a declaration or a set-builder makes a symbol, not a value, is in it
# twice: as x and as ?x.  Where x has a value,  x |-> e  is an entry of a mapping with the key x, not a function
def with_value(scope, x): return (scope | {x}) - {'?' + x}
def with_symbol(scope, x): return scope | {x, '?' + x}

class Hum:
    def __init__(self, doc2):
        self.doc = doc2
        self.classes = set()                                  # the classes that the program itself declares
        self.infix = {}
        self.prefix = {}
        for e in doc2.entries:
            if e['role'] in ('infixl', 'infixr', 'infix'): self.infix[e['hum']] = (e['prec'], e['role'])
            if e['role'] == 'prefix': self.prefix[e['hum']] = e['prec']

    # -- classes.  A set can stand in the place of a class (docs/spec Definition 7.1); the names of the scope are values
    def class_atom(self, ts, i, scope=frozenset()):
        t = ts[i]
        if t == ('OP', '('):
            try:
                c, j = self.class_expr(ts, i + 1, scope)
                if ts[j] == ('OP', ')'): return c, j + 1
            except (SyntaxError, AssertionError, IndexError): pass
            return self.set_label(ts, i, scope)
        if t in (('OP', '{'), ('OP', '[')) or (t[0] == 'ID' and t[1] in scope): return self.set_label(ts, i, scope)
        assert t[0] == 'ID', f"class expected, found {t}"
        applied = i + 1 < len(ts) and ts[i + 1] == ('OP', '(')
        e = self.doc.find(t[1], ('class',))
        if e is None:
            if t[1] not in self.classes: return self.set_label(ts, i, scope)
            name = t[1]
        else: name = e['rhs'][-1 if applied else 0]           # Poly alone is the class ℚ[i][x], Poly(C) the polynomials over C
        if name in CLASS_VARS: return ('V', name), i + 1
        if not applied: return ('K', name, ()), i + 1
        args, i = self.class_args(name, ts, i + 2)
        return ('K', name, tuple(args)), i

    def set_label(self, ts, i, scope):
        """a set in the place of a class"""
        s, j = self.atom(ts, i, scope)
        return label_class(source_text(ts[i:j]), s), j

    def class_args(self, name, ts, i):
        """the arguments of a class: classes, numbers, and lists of numbers"""
        out = []
        while True:
            if ts[i][0] == 'NUM':
                n, i = static_sum(ts, i)
                if n < 0: raise SyntaxError("a static parameter is a natural number, or a list of integers")
                if name == 'GF' and len(out) == 1:            # GF(p, n) with a degree n: the default modulus
                    out.append(('K', list_code(default_modulus(numeral_value(out[0][1]), n)), ()))
                else: out.append(('K', int_numeral_text(n), ()))
            elif ts[i] == ('OP', '['):
                items, i = [], i + 1
                while ts[i] != ('OP', ']') or items:
                    n, i = static_sum(ts, i); items.append(n)
                    if ts[i] == ('OP', ','): i += 1; continue
                    if ts[i] != ('OP', ']'): raise SyntaxError(STATIC)
                    break
                i += 1
                if name == 'GF' and out:                      # a polynomial over Zmod(p): the coefficients reduced, no zero at the end
                    p = numeral_value(out[0][1])
                    if p is not None:
                        items = [x % max(p, 1) for x in items]
                        while items and items[-1] == 0: items.pop()
                out.append(('K', list_code(items), ()))
            else:
                a, i = self.class_expr(ts, i); out.append(a)
            if ts[i] == ('OP', ','): i += 1; continue
            assert ts[i] == ('OP', ')'), "missing ) in class"
            return out, i + 1

    @staticmethod
    def labelled(c, e):
        """e in C, or e in S with the label of the class of the elements of the set S with its guard (docs/spec Definition 7.1)"""
        s = label_set(c)
        return ('asc', e, c) if s is None else ('app', ('var', 'hum:label'), [('str', label_text(c)), s, e])

    def class_expr(self, ts, i, scope=frozenset()):
        left, i = self.class_atom(ts, i, scope)
        if i < len(ts) and ts[i] == ('OP', '->'):
            right, i = self.class_expr(ts, i + 1, scope)
            return ('K', '→', (left, right)), i
        return left, i

    # -- terms
    def number(self, text):
        if '.' not in text: return ('num', int_numeral_text(int(text)))
        a, b = text.split('.')
        n, d = int(a + b), 10 ** len(b)
        return ('app', ('var', 'hum:/'), [('num', int_numeral_text(n)), ('num', int_numeral_text(d))])

    def atom(self, ts, i, scope):
        t = ts[i]
        if t[0] == 'NUM': return self.number(t[1]), i + 1
        if t[0] == 'STR': return text_term(t[1], 'hum:nil', 'hum:cons'), i + 1
        if t[0] == 'CHR': return ('chr', t[1]), i + 1
        if t == ('OP', '['):                              # list literal  [a, b, c]  =  cons(a, cons(b, cons(c, nil)))
            items, i = [], i + 1
            if ts[i] != ('OP', ']'):
                while True:
                    a, i = self.expr(ts, i, 0, scope); items.append(a)
                    if ts[i] == ('OP', ','): i += 1; continue
                    break
            assert ts[i] == ('OP', ']'), "missing ] in list"
            e = ('var', 'hum:nil')
            for a in reversed(items): e = ('app', ('var', 'hum:cons'), [a, e])
            return e, i + 1
        if t == ('OP', '{'): return self.braces(ts, i, scope)
        if t == ('OP', '('):
            e, i = self.expr(ts, i + 1, 0, scope)
            assert ts[i] == ('OP', ')'), "missing )"
            return e, i + 1
        assert t[0] == 'ID', f"unexpected {t}"
        name = t[1]
        if name not in scope:
            lit = self.doc.find(name, ('literal',))
            if lit is not None and not (i + 1 < len(ts) and ts[i + 1] == ('OP', '(')):
                return ('num', lit['rhs'][0]), i + 1
        head = ('var', name) if (name in scope or self.doc.find(name, ('value',)) is None) else ('var', 'hum:' + name)
        if i + 1 < len(ts) and ts[i + 1][0] == 'STR':     # sym "x", unknown "x": a name applied to the literal after it
            return ('app', head, [('str', ts[i + 1][1])]), i + 2
        if i + 1 < len(ts) and ts[i + 1] == ('OP', '('):
            args, i = [], i + 2
            if ts[i] == ('OP', ')'): i += 1
            else:
                while True:
                    a, i = self.expr(ts, i, 0, scope); args.append(a)
                    if ts[i] == ('OP', ','): i += 1; continue
                    assert ts[i] == ('OP', ')'), "missing ) in call"; i += 1; break
            return ('app', head, args), i
        return head, i + 1

    def braces(self, ts, i, scope):
        """{ x in D | φ }, the x of D at which the statement φ is true, is  [{(sym "x") in D}] setb(x, φ);  { a, b, … }  is  enum([a, b, …])"""
        i += 1
        if i + 1 < len(ts) and ts[i][0] == 'ID' and ts[i + 1] == ('ID', 'in'):
            name = ts[i][1]
            c, i = self.class_expr(ts, i + 2, scope)
            if i >= len(ts) or ts[i] != ('OP', '|'): raise SyntaxError(f"write  {{ {name} in <Class> | statement }}  for a set,  [{{(sym \"{name}\") in <Class>}}] statement  for an embedded declaration")
            k = i + 1
            body, i = self.expr(ts, k, 0, with_symbol(scope, name))
            if i >= len(ts) or ts[i] != ('OP', '}'): raise SyntaxError("missing } in a set")
            return ('embed', [(name, c)], ('app', ('var', 'hum:setb'), [('var', name), body, ('str', source_text(ts[k:i]))])), i + 1
        items = []
        if i < len(ts) and ts[i] != ('OP', '}'):
            while True:
                a, i = self.expr(ts, i, 0, scope); items.append(a)
                if i < len(ts) and ts[i] == ('OP', ','): i += 1; continue
                break
        if i >= len(ts) or ts[i] != ('OP', '}'): raise SyntaxError("missing } in a set")
        maplets = sum(a[0] == 'app' and a[1] == ('var', 'hum:maplet') for a in items)
        if 0 < maplets < len(items): raise SyntaxError("a mapping lists maplets  a |-> b  only, a set lists elements only")
        e = ('var', 'hum:nil')
        for a in reversed(items): e = ('app', ('var', 'hum:cons'), [a, e])
        return ('app', ('var', 'hum:mapping' if maplets else 'hum:enum'), [e]), i + 1

    def quantifier(self, q, ts, i, scope):
        """forall x in S within b . φ,  exists x in S . φ : the quantifiers over a set, a list or a class, with a binder (docs/spec §16.4)"""
        name = ts[i][1]
        c, i = self.class_expr(ts, i + 2, scope)
        args = []
        if i < len(ts) and ts[i] == ('ID', 'within'):
            b, i = self.expr(ts, i + 1, 0, scope); args.append(b)
        if i >= len(ts) or ts[i] != ('OP', '.'): raise SyntaxError(f"write  {q} {name} in <set or class> . statement")
        body, i = self.expr(ts, i + 1, 0, with_value(scope, name))
        cls, dom = (c, ('asc', ('var', 'everyᴷ'), ('K', 'Dset', (c,)))) if label_set(c) is None else (None, label_set(c))
        return ('app', ('var', 'hum:' + q), [('lam', [(name, cls)], body), dom] + args), i

    def embedded(self, ts, i, scope):
        """[{(sym "x") in D, sym "y", …}] φ  ->  ('embed', [(name, class)], φ): a binder in front of a statement, as far to the
        right as a λ reaches.  Its operand is a syntactic list of names, each the expression of an independent declaration."""
        def name_at(i):
            if i + 1 < len(ts) and ts[i] == ('ID', 'sym') and ts[i + 1][0] == 'STR': return ts[i + 1][1], i + 2
            raise SyntaxError('an embedded declaration lists names: [{(sym "x") in D, sym "y"}] statement')
        names, i = [], i + 2
        while True:
            if i < len(ts) and ts[i] == ('OP', '('):
                n, i = name_at(i + 1)
                if i + 1 >= len(ts) or ts[i] != ('OP', ')') or ts[i + 1] != ('ID', 'in'):
                    raise SyntaxError(f'write  (sym "{n}") in <Class>  in an embedded declaration')
                c, i = self.class_expr(ts, i + 2, scope)
            else:
                (n, i), c = name_at(i), CODE
            names.append((n, c))
            if i < len(ts) and ts[i] == ('OP', ','): i += 1; continue
            break
        if ts[i:i + 2] != [('OP', '}'), ('OP', ']')]: raise SyntaxError("missing }] in an embedded declaration")
        if i + 2 == len(ts): raise SyntaxError("an embedded declaration stands in front of a statement")
        for n, _ in names: scope = with_symbol(scope, n)
        body, i = self.expr(ts, i + 2, 0, scope)
        return ('embed', names, body), i

    def expr(self, ts, i, minprec, scope):
        if ts[i:i + 2] == [('OP', '['), ('OP', '{')]:            # a declaration when a name  sym "x"  follows, else a list of sets
            j = i + 3 if ts[i + 2:i + 3] == [('OP', '(')] else i + 2
            if j + 1 < len(ts) and ts[j] == ('ID', 'sym') and ts[j + 1][0] == 'STR': return self.embedded(ts, i, scope)
        if ts[i] in (('ID', 'forall'), ('ID', 'exists')) and i + 2 < len(ts) and ts[i + 1][0] == 'ID' and ts[i + 2] == ('ID', 'in') and ts[i][1] not in scope:
            return self.quantifier(ts[i][1], ts, i + 1, scope)
        # lambda:  x in Class |-> body
        if ts[i][0] == 'ID' and i + 1 < len(ts) and ts[i + 1] == ('ID', 'in'):
            name = ts[i][1]
            c, j = self.class_expr(ts, i + 2, scope)
            if j < len(ts) and ts[j] == ('OP', '|->'):
                if name in scope and '?' + name not in scope: # the name has a value here, so this is a key expression, not a binder
                    body, j = self.expr(ts, j + 1, 0, scope)
                    return ('app', ('var', 'hum:maplet'), [self.labelled(c, ('var', name)), body]), j
                body, j = self.expr(ts, j + 1, 0, with_value(scope, name))
                return ('lam', [(name, c)], body), j
        # prefix operators
        t = ts[i]
        key = t[1] if t[0] in ('OP', 'ID') else None
        if key in self.prefix and t[0] in ('OP', 'ID') and not (t[0] == 'ID' and key in scope):
            arg, i = self.expr(ts, i + 1, self.prefix[key], scope)
            left = ('app', ('var', 'hum:prefix ' + key), [arg])
        else:
            left, i = self.atom(ts, i, scope)
        while i < len(ts):
            if ts[i][0] in ('OP', 'ID') and ts[i][1] in self.infix:
                op = ts[i][1]; prec, kind = self.infix[op]
                if prec < minprec: break
                right, i = self.expr(ts, i + 1, prec + 1 if kind != 'infixr' else prec, scope)
                left = ('app', ('var', 'hum:' + op), [left, right])
            elif minprec == 0 and ts[i] == ('ID', 'in'):      # e in C, e in S: an ascription, below every operator
                c, i = self.class_expr(ts, i + 1, scope); left = self.labelled(c, left)
            elif minprec == 0 and ts[i] == ('OP', '|->'):
                body, i = self.expr(ts, i + 1, 0, scope)
                return ('app', ('var', 'hum:maplet'), [left, body]), i
            else: break
        return left, i

    # -- the declaration of a class: shorthand for a declaration of the class, its record, and the functions between it and what it is made of
    def new_class(self, t):
        if t is None: return None
        if t[0] == 'ID' and self.doc.find(t[1], ('class',)) is None and t[1] not in self.classes: return t[1]
        raise SyntaxError(f"name occupied: {show_tok(t)} is already a class")

    @staticmethod
    def class_params(r):
        """the parameters (a, b, …) of a class, renamed to the class variables:  (the tokens after them, their number)"""
        names, m, i = ['alpha', 'beta', 'gamma'], {}, 0
        if r[:1] == [('OP', '(')]:
            i = 1
            while True:
                t = r[i:i + 2]
                if len(t) < 2 or t[0][0] != 'ID' or t[1] not in (('OP', ','), ('OP', ')')) or len(m) == 3 or t[0][1] in m:
                    raise SyntaxError("the parameters of a class are up to three different names:  data Bin(a) = Leaf | Node(Bin(a), a, Bin(a))")
                m[t[0][1]] = names[len(m)]; i += 2
                if t[1] == ('OP', ')'): break
        return [('ID', m[t[1]]) if t[0] == 'ID' and t[1] in m else t for t in r[i:]], len(m)

    def data_statement(self, ts):
        """data T(a, …) = K₀(A, …) | K₁(…) | …  and further declarations after  and"""
        parts = [[]]
        for t in ts:
            if t == ('ID', 'and'): parts.append([])
            else: parts[-1].append(t)
        heads = []
        for p in parts:
            if not p: raise SyntaxError("data <Class> = <constructor> | …")
            heads.append(self.new_class(p[0]))
        self.classes.update(heads); group = set(heads); datas = []
        inside = lambda c: c[0] == 'K' and (c[1] in group or any(inside(x) for x in c[2]))
        own = lambda c: c[0] == 'K' and c[1] in group and not any(inside(x) for x in c[2])
        for p, name in zip(parts, heads):
            r, k = self.class_params(p[1:])
            if r[:1] != [('OP', '=')]: raise SyntaxError(f"missing = in the declaration of the class {name}")
            vs = [('V', v) for v in CLASS_VARS_IN_ORDER[:k]]
            cons, i = [], 1
            while True:
                if i >= len(r) or r[i][0] != 'ID': raise SyntaxError(f"a constructor of {name} is a name")
                kn = r[i][1]; i += 1
                if any(c[0] == kn for c in cons): raise SyntaxError(f"name occupied: the constructor {kn} is declared twice")
                fields = []
                if r[i:i + 1] == [('OP', '(')]: fields, i = self.class_args(name, r, i + 1)
                for f in fields:
                    simple = own(f) or not inside(f) or (f[0] == 'K' and f[1] in ('𝔏', 'Set') and len(f[2]) == 1 and own(f[2][0]))
                    if not simple:
                        raise SyntaxError(f"{name}: a field of {kn} is the class itself, a List or a Set of it, or a class that does not mention it: "
                                          "a deeper use goes through a class of its own")
                cons.append((self.spec_name(kn), fields))
                if i == len(r): break
                if r[i] != ('OP', '|'): raise SyntaxError(f"unexpected {r[i]}")
                i += 1
            datas.append((name, ('K', name, tuple(vs)), [('K', '𝔎', (v,)) for v in vs], cons, vs))
        full, more = set(), True                              # inhabited: some constructor needs only values of inhabited classes
        while more:
            more = [n for n, _, _, cons, _ in datas if n not in full
                    and any(not any(f[0] == 'K' and f[1] in group and f[1] not in full for f in fs) for _, fs in cons)]
            full.update(more)
        for n in heads:
            if n not in full: raise SyntaxError(f"the class {n} has no value: every constructor needs a value of the class itself")
        var = lambda n: ('var', n)
        app = lambda f, *xs: ('app', var(f), list(xs))
        num = lambda k: ('num', int_numeral_text(k))
        rec_of = lambda c: ('asc', var('𝔎'), c)
        leaves = [f for d in datas for _, fs in d[3] for f in fs if not inside(f)]
        out = []
        for n, cls, ps, _, _ in datas: out.append(('decl', n, arrows([STAR] * len(ps), STAR)))
        for n, cls, ps, _, _ in datas:
            out += [('decl', record_name(n), arrows(ps, ('K', '𝔎', (cls,)))), ('fact', app('⊩', var(record_name(n))))]
        for n, cls, ps, cons, vs in datas:
            label = app('nmᴰ′', ('str', n), list_term([app('nmᴷ', rec_of(v)) for v in vs]))
            erased = lambda fs: list_term([app('fdᴷ', rec_of(f)) for f in fs])
            out.append(('def', record_name(n), [], app('dataᴷ', label, erased(leaves), list_term([app('⊗', ('str', k), erased(fs)) for k, fs in cons]))))
            many = len(cons) > 1
            for i, (k, fs) in enumerate(cons):
                xs = [f'x{j + 1}' for j in range(len(fs))]
                out.append(('decl', k, arrows(ps + fs, cls)))
                out.append(('def', k, xs, app('knᴰ' if many else 'roᴰ', num(i), list_term([app('enᴷ', var(x)) for x in xs]))))
                if many: out += [('decl', 'is_' + k, arrows([cls], ('K', '𝔹', ()))), ('def', 'is_' + k, ['x'], app('isᴰ', num(i), var('x')))]
                for j, f in enumerate(fs):
                    part = f'{k}_{j + 1}'
                    out.append(('decl', part, arrows(ps + [cls], f)))
                    out.append(('def', part, ['x'], app('pjᴰ', rec_of(f), num(i), num(j), var('x')) if many else app('prᴰ', rec_of(f), num(j), var('x'))))
        return out

    def class_statement(self, ts):
        """class C from D := r"""
        name = self.new_class(ts[0]) if ts else None
        if name is None: raise SyntaxError("class <Class> from <Class> := <record>")
        r, k = self.class_params(ts[1:])
        if r[:1] != [('ID', 'from')]: raise SyntaxError(f"a class is made from another one:  class {name} from <Class> := <record>")
        base, i = self.class_expr(r, 1)
        if r[i:i + 1] != [('OP', ':=')]: raise SyntaxError("missing :=")
        self.classes.add(name)
        body, j = self.expr(r, i + 1, 0, set())
        if j != len(r): raise SyntaxError(f"unexpected {r[j]}")
        vs = [('V', v) for v in CLASS_VARS_IN_ORDER[:k]]; ps = [('K', '𝔎', (v,)) for v in vs]; cls = ('K', name, tuple(vs))
        rec, own, to, frm = record_name(name), f'ℭ‹{name}›', 'to_' + name, 'from_' + name
        var = lambda n: ('var', n)
        app = lambda f, *xs: ('app', var(f), list(xs))
        label = app('nmᴰ′', ('str', name), list_term([app('nmᴷ', ('asc', var('𝔎'), v)) for v in vs]))
        made = ('asc', var(own), ('K', '𝔎', (base,))) if k else var(own)          # the class says which one, when the declaration has parameters
        return [('decl', name, arrows([STAR] * k, STAR)),
                ('decl', own, arrows(ps, ('K', '𝔎', (base,)))), ('def', own, [], body),
                ('decl', rec, arrows(ps, ('K', '𝔎', (cls,)))), ('fact', app('⊩', var(rec))), ('def', rec, [], app('rnᴰ', ('str', name), label, made)),
                ('decl', to, arrows(ps + [base], cls)), ('def', to, ['x'], app('toᴰ', label, made, var('x'))),
                ('decl', frm, arrows(ps + [cls], base)), ('def', frm, ['x'], app('asᴰ', var('x')))]

    # -- statements
    def spec_name(self, name):
        e = self.doc.find(name, ('value',))
        if e is not None and len(e['rhs']) == 1 and not re.fullmatch(r'[01.]+', e['rhs'][0]): return e['rhs'][0]
        return name

    def statement(self, line):
        ts = lex_hum(line)
        if len(ts) > 1 and ts[1][0] == 'ID' and ts[1][1] != 'in':
            if ts[0] == ('ID', 'data'): return self.data_statement(ts[1:])
            if ts[0] == ('ID', 'class'): return self.class_statement(ts[1:])
        # class subseteq class
        for k, t in enumerate(ts):
            if t == ('ID', 'subseteq'):
                a, i = self.class_expr(ts, 0); assert i == k
                b, j = self.class_expr(ts, k + 1); assert j == len(ts)
                return [('fact', ('app', ('var', '⊆'), [type_to_term(a), type_to_term(b)]))]
        assert ts[0][0] == 'ID', f"statement must start with a name: {line!r}"
        name = ts[0][1]; i = 1; params = []
        if ts[i] == ('OP', '('):
            i += 1
            while ts[i] != ('OP', ')'):
                params.append(ts[i][1]); i += 1
                if ts[i] == ('OP', ','): i += 1
            i += 1
        assert ts[i] == ('ID', 'in'), f"declare the class first:  {name} in <Class> := …"
        cls, i = self.class_expr(ts, i + 1)
        if i == len(ts):                                  # name in Class   (no :=): the checker reports the missing definition
            if params: raise SyntaxError(f"{name}: a declaration without := takes no parameters")
            return [('decl', self.spec_name(name), cls)]
        assert ts[i] == ('OP', ':='), "missing :="
        body, j = self.expr(ts, i + 1, 0, set(params))
        assert j == len(ts), f"unexpected {ts[j]}"
        sp = self.spec_name(name)
        return [('decl', sp, cls), ('def', sp, params, body)]

    def statements(self, text):
        out = []
        for ln in logical_lines(text): out += self.statement(ln)
        return out

CLASS_VARS_IN_ORDER = ['α', 'β', 'γ']
STAR = ('K', '𝒦', ())

def record_name(c): return f'𝔎‹{c}›'

def arrows(ps, r):
    for p in reversed(ps): r = ('K', '→', (p, r))
    return r

def list_term(xs):
    e = ('var', '⊘')
    for x in reversed(xs): e = ('app', ('var', '∷'), [x, e])
    return e

def type_to_term(t):
    if t[0] == 'V': return ('var', t[1])
    if not t[2]: return ('var', t[1])
    return ('app', ('var', t[1]), [type_to_term(a) for a in t[2]])
