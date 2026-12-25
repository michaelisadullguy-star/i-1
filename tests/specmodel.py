"""specmodel.py -- the codes and the values of the specification in Python: an independent model for tests/test_spec.py.

A code is a string of the digits 0 and 1 without leading zeros (or "0"); its position is that string read in base 2, its number the same digits read in
base i − 1 (docs/spec, section 2).  Nothing here is taken from the library: only the change of base is shared with pymo/base_b.py."""
import itertools, re
from fractions import Fraction as F
from math import gcd as zgcd
from base_b import numeral, to_digits, val as value_of_digits


class No(Exception):
    """not a code of the class"""


def num(z): return numeral(to_digits(z)) if z != (0, 0) else '0'                # the code of a Gaussian integer
def val(w): return value_of_digits([int(c) for c in reversed(w)])               # the Gaussian integer of a code
def at(n): return bin(n)[2:]                                                    # the code at a position
def pos(w): return int(w, 2)

# ---- Gaussian integers
def sub(a, b): return (a[0] - b[0], a[1] - b[1])
def mul(a, b): return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])
def norm(a): return a[0] ** 2 + a[1] ** 2
def quo(z, w):
    if w == (0, 0): return (0, 0)
    p, n = mul(z, (w[0], -w[1])), norm(w); f = lambda a: (2 * a + n) // (2 * n)
    return (f(p[0]), f(p[1]))
def rem(z, w): return sub(z, mul(quo(z, w), w))
def assoc(z):
    while z != (0, 0) and not (z[0] > 0 and z[1] >= 0): z = mul(z, (0, 1))
    return z
def gcd(z, w):
    while w != (0, 0): z, w = w, rem(z, w)
    return assoc(z)

# ---- pairs and lists of codes (Theorem 2.6, Lemma 2.9)
def pair(x, y):
    a, b = x[::-1], y[::-1]; n = max(len(a), len(b))
    return ''.join((a[k] if k < len(a) else '0') + (b[k] if k < len(b) else '0') for k in range(n))[::-1].lstrip('0') or '0'
def split(w):
    r = w[::-1]; f = lambda t: t[::-1].lstrip('0') or '0'
    return f(r[0::2]), f(r[1::2])
def block(w):
    l = bin(len(w) + 1)[2:]
    return '1' * (len(l) - 1) + '0' + l[1:] + w
def join(ws): return ''.join(map(block, ws)) or '0'
def blocks(w):
    """the codes whose blocks make up w, or None"""
    if w == '0': return []
    out, i = [], 0
    while i < len(w):
        k = 0
        while i + k < len(w) and w[i + k] == '1': k += 1
        l = '1' + w[i + k + 1:i + 2 * k + 1]
        if k == 0 or i + k >= len(w) or len(l) != k + 1: return None
        n = int(l, 2) - 1; i += 2 * k + 1; u = w[i:i + n]; i += n
        if n == 0 or i > len(w) or (u != '0' and u[0] == '0'): return None
        out.append(u)
    return out
def finite(ws): return join(sorted(set(ws), key=pos))                           # the code of a finite set of codes

# ---- the classes: a function from a code to the text of its value, which raises No outside the representation set (Definitions 6.5, 6.11, 8.1, 13.3)
def _blocks(w):
    b = blocks(w)
    if b is None: raise No
    return b
def _rising(bs):
    if any(pos(a) >= pos(b) for a, b in zip(bs, bs[1:])): raise No
    return bs
def integer(w):
    a, b = val(w)
    if b: raise No
    return str(a)
def natural(w):
    if int(integer(w)) < 0: raise No
    return integer(w)
def boolean(w):
    if w not in ('1', '10'): raise No
    return 'true' if w == '1' else 'false'
def code(w): return f'code("{w}")'
def lists(f): return lambda w: '[' + ', '.join(f(u) for u in _blocks(w)) + ']'
def sets(f): return lambda w: '{' + ', '.join(f(u) for u in _rising(_blocks(w))) + '}'
def pairs(f, g): return lambda w: 'pair({}, {})'.format(f(split(w)[0]), g(split(w)[1]))
def sums(f, g):
    def show(w):
        t, y = split(w)
        if t not in '01': raise No
        return f'inl({f(y)})' if t == '0' else f'inr({g(y)})'
    return show
def maps(f, g):
    def show(w):
        ps = [split(u) for u in _rising(_blocks(w))]; out = [f'{f(x)} |-> {g(y)}' for x, y in ps]
        if len({x for x, _ in ps}) < len(ps): raise No
        return '{' + ', '.join(out) + '}'
    return show
def pure(w): return '{' + ', '.join(pure(u) for u in _rising(_blocks(w))) + '}'
def bits(w): return '{' + ', '.join(map(str, sorted((k for k, c in enumerate(w[::-1]) if c == '1'), key=lambda k: pos(num((k, 0)))))) + '}'
def zmod(n):
    def show(w):
        if int(natural(w)) >= n: raise No
        return f'zmod({natural(w)})'
    return show
def data(ks):
    """an algebraic data type with the constructors ks = [(name, classes of the fields)] (Definition 14.4)"""
    def show(w):
        b = _blocks(w)
        if len(ks) > 1:
            if not b or pos(b[0]) >= len(ks): raise No
            (k, fs), b = ks[pos(b[0])], b[1:]
        else: k, fs = ks[0]
        if len(b) != len(fs): raise No
        return k + ('(' + ', '.join(f(u) for f, u in zip(fs, b)) + ')' if fs else '')
    return show
def rose(w): return data([('Rose', [natural, lists(rose)])])(w)

# ---- the codes of values
def text(s):
    n = 0
    for c in s: n = n * 0x110000 + (ord(c) or 0x110000)
    return num((n, 0))
def rational(re_, im=F(0)):
    d = re_.denominator * im.denominator // zgcd(re_.denominator, im.denominator)
    p, q = (int(re_ * d), int(im * d)), (d, 0); g = gcd(p, q); p, q = quo(p, g), quo(q, g)
    while not (q[0] > 0 and q[1] >= 0): p, q = mul(p, (0, 1)), mul(q, (0, 1))
    return pair(num(p), num(q))
def rank(n):
    """the pure sets of rank at most n"""
    s = [frozenset()]
    for _ in range(n): s = [frozenset(c) for r in range(len(s) + 1) for c in itertools.combinations(s, r)]
    return s
def pure_code(x): return finite([pure_code(y) for y in x])
def pure_text(x): return '{' + ', '.join(map(pure_text, x)) + '}'
def factorisation(z):
    """the code of the factorisation: the blocks of the unit and of the list of the pairs ⟨π, e⟩ (Definitions 15.4, 15.6)"""
    primes, u = [], z
    for n in range(2, norm(z) + 1):
        for a in range(1, int(n ** .5) + 1):
            b = round((n - a * a) ** .5)
            if a * a + b * b != n: continue
            e = 0
            while u != (0, 0) and rem(u, (a, b)) == (0, 0): u, e = quo(u, (a, b)), e + 1    # the smaller divisors are gone: (a, b) is a prime
            if e: primes.append(pair(num((a, b)), num((e, 0))))
    return join([num(u), join(primes)])

# ---- statements of the decision core as expressions of Python over F
def statement(t):
    t = re.sub(r'(?<![\w.])(\d+)(/\d+)?', lambda m: f"F('{m.group(0)}')", t.replace('/=', '!='))
    t = re.sub(r'\btrue\b', 'True', t); t = re.sub(r'\bfalse\b', 'False', t)
    while ' implies ' in t:                                                     # A implies B, both in brackets
        i = t.index(' implies '); j = i - 1; d = 0
        while True:
            d += (t[j] == ')') - (t[j] == '(')
            if d == 0: break
            j -= 1
        k = i + 9; d = 0
        while True:
            d += (t[k] == '(') - (t[k] == ')'); k += 1
            if d == 0: break
        t = t[:j] + '((not ' + t[j:i] + ') or ' + t[i + 9:k] + ')' + t[k:]
    return compile(t, 'statement', 'eval')
