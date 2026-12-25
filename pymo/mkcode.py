"""mkcode.py -- the state tables of the reference algorithms of docs/spec §4, written into lib/code.imo between the markers
⍝ <mkcode>  and  ⍝ </mkcode>.

  Definition 4.3   for t ∈ ℤ[i]:  o(t) = (Re t + Im t) mod 2,  τ(t) = (t − o(t))/(i − 1);  the carries of the digit sums S are the least
                   set that contains 0 and is closed under  c ↦ τ(s + c),  s ∈ S.
  Theorem 4.4      C₊ (S = 0, 1, 2) and C₋ (S = −1, 0, 1) have 15 elements each, C∼ (S = 0, −1) has 5.
  Theorem 4.11     the block machine of the real and the imaginary part: three carries −1, 0, 1 on the blocks of four digits.

The closures are computed here from the definition, and every set is checked against the size the theorem states.  A state of a machine
is a function of the digits that are left; when they are exhausted, what is left to write is the code of the carry.

  python3 pymo/mkcode.py           rewrite the generated block of lib/code.imo
  python3 pymo/mkcode.py --check   only check that the block is up to date"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from base_b import to_digits, numeral
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def out(t): return (t[0] + t[1]) % 2
def nxt(t):
    a, b = t[0] - out(t), t[1]                     # (a + b·i)/(i − 1) = (a + b·i)(−1 − i)/2
    x, y = -a + b, -a - b
    assert x % 2 == 0 and y % 2 == 0
    return (x // 2, y // 2)

def closure(S):
    seen, todo = [(0, 0)], [(0, 0)]
    while todo:
        c = todo.pop(0)
        for s in S:
            n = nxt((c[0] + s, c[1]))
            if n not in seen: seen.append(n); todo.append(n)
    return sorted(seen, key=lambda c: (len(numeral(to_digits(c))), numeral(to_digits(c))))

LETTERS = 'abcdefghijklmno'
def num(c): return f"(◀ {numeral(to_digits(c))})"
def dig(b): return '⊤' if b else '⊥'

def machine(prefix, C, two, title):
    """the transducer of the digit sums: two(θ, ι) the digit sum of the two digits, for a machine with one or two inputs"""
    name = {c: prefix + LETTERS[k] + 'ᵏ' for k, c in enumerate(C)}
    L = [f"⍝ {title}"]
    L += [f"{name[c]} ∶ 𝔇 → 𝔇 → 𝔇" for c in C]
    for c in C:
        def cell(x, y, a, b):
            t = (c[0] + two(x, y), c[1])
            return f"(∷ {dig(out(t))} ({name[nxt(t)]} {a} {b}))"
        full = f"(θ (ι {cell(1, 1, 'ξ′', 'η′')} {cell(1, 0, 'ξ′', 'η′')}) (ι {cell(0, 1, 'ξ′', 'η′')} {cell(0, 0, 'ξ′', 'η′')}))"
        left = f"(θ {cell(1, 0, 'ξ′', '⊥')} {cell(0, 0, 'ξ′', '⊥')})"
        right = f"(ι {cell(0, 1, '⊥', 'η′')} {cell(0, 0, '⊥', 'η′')})"
        L.append(f"{name[c]} ξ η ≔ (ξ (θ ξ′ ↦ (η (ι η′ ↦ {full}) {left})) (η (ι η′ ↦ {right}) {num(c) if c != (0, 0) else '⊥'}))")
    return L

def negator(C):
    name = {c: 'neg' + LETTERS[k] + 'ᵏ' for k, c in enumerate(C)}
    L = ["⍝ C∼, the negation: 5 carries (Theorem 4.4(c)); a state reads one digit"]
    L += [f"{name[c]} ∶ 𝔇 → 𝔇" for c in C]
    for c in C:
        cell = lambda y: (lambda t: f"(∷ {dig(out(t))} ({name[nxt(t)]} ξ′))")((c[0] - y, c[1]))
        L.append(f"{name[c]} ξ ≔ (ξ (θ ξ′ ↦ (θ {cell(1)} {cell(0)})) {num(c) if c != (0, 0) else '⊥'})")
    return L

def blocks():
    """Theorem 4.11: on a block with the integer r put t = r + c, write the digit e = t mod 4 as the block (h, h, 0, l), carry (e − t)/4"""
    L = ["⍝ the block machine (Theorem 4.11): reᵏ and imᵏ read four digits d₀ d₁ d₂ d₃ at a time; the carry σ is ⋖ (−1), ≖ (0) or ⋗ (1)"]
    carry = {-1: '⋖', 0: '≖', 1: '⋗'}
    def put(e, rest): return f"(∷ {dig(e & 1)} (∷ ⊥ (∷ {dig(e >> 1)} (∷ {dig(e >> 1)} {rest}))))"
    def step(f, r):
        cells = []
        for c in (-1, 0, 1):
            t = r + c; e = t % 4; d = (e - t) // 4
            assert -1 <= d <= 1
            cells.append(put(e, f"({f} τ {carry[d]})"))
        return f"(σ {' '.join(cells)})"
    end = {0: '⊥', 1: put(1, '⊥'), -1: put(3, put(1, '⊥'))}
    tail = f"(σ {end[-1]} {end[0]} {end[1]})"
    for f, val in (('reᵏ', lambda a, b, c, d: a - b + 2 * d), ('imᵏ', lambda a, b, c, d: b - 2 * c + 2 * d)):
        L.append(f"{f} ∶ 𝔇 → 𝔒 → 𝔇")
        L.append(f"{f}′ ∶ 𝔹 → 𝔹 → 𝔹 → 𝔹 → 𝔇 → 𝔒 → 𝔇")
        L.append(f"{f} ξ σ ≔ ((∅ ξ) {tail} ({f}′ (⌃ ξ) (⌃ (⌄ ξ)) (⌃ (⌄ (⌄ ξ))) (⌃ (⌄ (⌄ (⌄ ξ)))) (⌄⁴ ξ) σ))")
        def sel(vs, got):
            if not vs: return step(f, val(*got))
            a, b = sel(vs[1:], got + [1]), sel(vs[1:], got + [0])
            return a if a == b else f"({vs[0]} {a} {b})"
        # the digit a value does not depend on is not tested
        L.append(f"{f}′ α β γ δ τ σ ≔ {sel(['α', 'β', 'γ', 'δ'], [])}")
    return L

def block():
    add, sub, neg = closure((0, 1, 2)), closure((-1, 0, 1)), closure((0, -1))
    assert (len(add), len(sub), len(neg)) == (15, 15, 5), "Theorem 4.4(a)"
    assert all(c[0] ** 2 + c[1] ** 2 <= 5 for c in add + sub + neg)
    for C in (add, sub, neg):
        for c in C:
            k = 0
            while c != (0, 0): c = nxt(c); k += 1
            assert k <= (4 if C is neg else 8), "the flush bound"
    L = ["⍝ <mkcode>  generated by pymo/mkcode.py — do not edit by hand"]
    L += machine('add', add, lambda x, y: x + y, "C₊, the adder: 15 carries; the states addaᵏ … addoᵏ are the rows 0, 1, 10, … of Table 1 of docs/spec")
    L += machine('sub', sub, lambda x, y: x - y, "C₋, the subtractor: 15 carries; the states subaᵏ … suboᵏ are the rows of Table 2")
    L += negator(neg) + blocks()
    return '\n'.join(L + ["⍝ </mkcode>"]) + '\n'

def main():
    p = os.path.join(ROOT, 'lib', 'code.imo')
    s = open(p, encoding='utf-8').read()
    a, b = s.index('⍝ <mkcode>'), s.index('⍝ </mkcode>')
    b = s.index('\n', b) + 1
    new = block()
    if '--check' in sys.argv:
        ok = s[a:b] == new
        print("up to date" if ok else "lib/code.imo: the generated tables are out of date"); return 0 if ok else 1
    open(p, 'w', encoding='utf-8').write(s[:a] + new + s[b:])
    print("the tables of lib/code.imo are written")
    return 0

if __name__ == '__main__':
    sys.exit(main())
