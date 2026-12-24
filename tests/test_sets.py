r"""test_sets.py -- definition sets (docs/predicates.md §7; docs/spec Definitions 8.3, 8.4 and 13.8):  {x in D | φ},  {a, b, …},  member,
union, inter, setminus, compl; their classes and simplest forms; the errors; the printed sets read back.       python3 tests/test_sets.py

The static errors are checked without building a machine; all the values are in ONE program, so the suite builds two machines."""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from harness import *
pymo_only('the readers, the checker and the printer')
import output, layers
from syntax import show_type

rep = Report()

def program(src, notation='hum', build=False):
    P = imo.Program()
    for f in imo.PRELUDE: P.add_file(f, trusted=True)
    for text, nt in ([(src, notation)] if isinstance(src, str) else src): P.add_text(text, f't.{nt}.imo', notation=nt)
    errs = P.check(collect=True)
    if build and not errs: P.build()
    return P, errs

def printed(P, name, mode='hum'): return output.Printer(P, mode).show(P.val(name), P.checker.sigs[name][0])
def raised(f):
    try: f(); return None
    except Exception as e: return e

HEAD = r'''x in \RR := sym "x"
y in \QQ := sym "y"
S in Cls(\RR) := {x in \RR | x^2 == 6}
T in Cls(\RR) := {t in \RR | t gt 0}
Root(c) in \QQ -> Cls(\RR) := {u in \RR | u^2 == c}
both(c) in \QQ -> Cls(\QQ) := {c, 2 * c}
more(t) in Cls(\RR) -> Cls(\RR) := union(t, {8})
has(t, a) in Cls(\QQ) -> \QQ -> Prop := member(a, t)
three in \NN := 3
one in Prop := member(1, {1, 2})
r in \RR := sym "r"
above(m) in \RR -> Cls(\RR) := {x in \RR | x gt m}
about in Prop := x gt 1
'''
VALUES = [   # (class, term, printed)
    # ---- set-builders
    (r'Cls(\RR)', 'S', '{-sqrt(6), sqrt(6)}'),
    (r'Cls(\QQ)', r'{x in \QQ | x^2 == 6}', '{}'),
    (r'Cls(\CC)', r'{z in \CC | z^2 == -1}', '{-i, i}'),
    (r'Cls(\RR)', r'{x in \RR | x gt 2}', r'{x in \RR | 2 lt x}'),
    (r'Cls(\ZZ)', r'{n in \ZZ | n^2 lt 10}', r'{n in \ZZ | -3 leq n and n leq 3}'),
    (r'Cls(\RR)', r'{x in \RR | true}', r'{x in \RR | true}'),
    (r'Cls(\RR)', r'{x in \RR | x == x + 1}', '{}'),
    (r'Cls(\RR)', r'{x in \RR | x == three}', '{3}'),
    (r'Cls(\RR)', r'{x in \RR | x + y == 3}', r'{x in \RR | x + y == 3}'),
    (r'Cls(\RR)', r'{x in \RR | member(x, S) or x == 1}', '{-sqrt(6), 1, sqrt(6)}'),
    (r'Cls(\RR)', r'{u in \RR | member(u, {v in \RR | v^2 == 2 - u})}', '{-2, 1}'),
    # ---- written-out sets
    (r'Cls(\RR)', '{}', '{}'),
    (r'Cls(\ZZ)', '{2, 1, 2}', '{1, 2}'),
    (r'Cls(\RR)', '{1, sqrt(2)}', '{1, sqrt(2)}'),
    (r'Cls(\RR)', '{exp(1), exp(1), 2, 1 + 1}', '{exp(1), 2}'),
    (r'Cls(\CC)', '{i, 1 + i}', '{i, 1 + i}'),
    # ---- the operations
    (r'Cls(\RR)', 'union(S, T)', r'{x in \RR | x == -sqrt(6) or 0 lt x}'),
    (r'Cls(\RR)', 'inter(S, T)', '{sqrt(6)}'),
    (r'Cls(\RR)', 'setminus(S, T)', '{-sqrt(6)}'),
    (r'Cls(\RR)', 'setminus(T, {1})', r'{t in \RR | (0 lt t and t lt 1) or 1 lt t}'),
    (r'Cls(\RR)', 'compl(T)', r'{t in \RR | t leq 0}'),
    (r'Cls(\ZZ)', 'compl({1, 2})', 'compl({1, 2})'),
    (r'Cls(\ZZ)', 'inter({1, 2}, {2, 5})', '{2}'),
    (r'Cls(\RR)', 'inter({sqrt(6), 7}, {7, exp(1)})', '{7}'),
    (r'Cls(\RR)', 'inter({7}, S)', '{}'),
    (r'Cls(\RR)', 'union(S, {1})', '{-sqrt(6), 1, sqrt(6)}'),
    # ---- membership is a statement
    ('Prop', 'member(sqrt(6), S)', 'true'),
    ('Prop', 'member(-3, T)', 'false'),
    ('Prop', r'member(2, {n in \ZZ | n gt 1})', 'true'),             # between numbers of ℚ the relation in the code is the one of ℚ
    ('Prop', r'member(2, {n in \ZZ | n lt 1})', 'false'),
    ('Prop', r'member(2, {n in \ZZ | n geq 2 and n leq 5 and n != 3})', 'true'),
    ('Prop', r'not member(1/2, {q in \QQ | q == 1}) and x gt 0', '0 lt x'),
    ('Prop', 'member(x, S)', 'x == -sqrt(6) or x == sqrt(6)'),
    ('Prop', 'not member(x, S)', 'x != -sqrt(6) and x != sqrt(6)'),
    ('Prop', 'member(x, T) and x lt 5', '0 lt x and x lt 5'),
    ('Prop', 'member(y, {1, 2})', 'y == 1 or y == 2'),
    ('Bool', 'member(3, {1, 2})', 'false'),
    ('Prop', 'one and x gt 0', '0 lt x'),
    # ---- sets as values: functions, lists, conditions, embedded declarations
    (r'Cls(\RR)', 'union(Root(1), Root(4))', '{-2, -1, 1, 2}'),
    (r'Cls(\QQ)', 'inter(both(3), both(6))', '{6}'),
    (r'Cls(\RR)', 'more({1, 2})', '{1, 2, 8}'),
    ('Prop', 'has({1, 2}, 2)', 'true'),
    (r'Cls(\RR)', 'if(1 == 1, S, T)', '{-sqrt(6), sqrt(6)}'),
    (r'List(Cls(\RR))', '[S, {1}, {sqrt(2)}, {}]', '[{-sqrt(6), sqrt(6)}, {1}, {sqrt(2)}, {}]'),
    (r'List(Cls(\QQ))', r'[{1, 1}, {x in \QQ | x^2 == 9}]', '[{1}, {-3, 3}]'),
    (r'List(Prop)', r'map(s in Cls(\RR) |-> member(x, s), [S, {1}])', '[x == -sqrt(6) or x == sqrt(6), x == 1]'),
    (r'Cls(\RR)', r'[{(sym "p") in \RR}] {x in \RR | x + p == 3 and p == 1}', r'{x in \RR | x == 2 and p == 1}'),
    ('Prop', r'[{(sym "p") in \RR}] member(2, {x in \RR | x + p == 3})', 'p == 1'),
    # a set-builder binds its name: it never meets another x (above, about: sets with an x of their own, applied to the parameter x)
    (r'Cls(\RR)', 'above(x)', r'{x_2 in \RR | x_2 - x gt 0}'),
    (r'Cls(\RR)', 'above(r)', r'{x in \RR | x - r gt 0}'),
    ('Prop', 'member(3, above(x))', 'x lt 3'),
    ('Prop', 'member(x, above(x))', 'false'),
    ('Prop', r'member(r, {u in \RR | member(5, {r in \RR | r == u})})', 'r == 5'),
    (r'Cls(\RR)', r'{x in \RR | member(x, above(x))}', '{}'),
    (r'Cls(\RR)', r'{x in \RR | member(3, above(x))}', r'{x in \RR | x lt 3}'),
    (r'Cls(\RR)', r'union({x in \RR | x^2 == 4}, {t in \RR | t == x})', r'{x_2 in \RR | x_2^2 == 4 or x_2 - x == 0}'),
    (r'Cls(\RR)', r'inter({t in \RR | t gt x}, {x in \RR | x lt 1})', r'{t in \RR | t lt 1 and t - x gt 0}'),
    (r'Cls(\RR)', r'{x in \RR | about and x lt 3}', r'{x_2 in \RR | x_2 lt 3 and 1 lt x}'),
    (r'Cls(\RR)', 'setb(x, x gt r)', r'{x in \RR | x - r gt 0}'),
]
STATIC = [   # (what, class, term, a part of the error)
    ("the condition is a number", r'Cls(\RR)', r'{w in \RR | w + 1}', 'the condition of a set is a statement, not a term of class'),
    ("the condition is a set", r'Cls(\RR)', r'{w in \RR | {w in \RR | w == 1}}', 'the condition of a set is a statement'),
    ("setb without a symbol", r'Cls(\RR)', 'setb(3, x gt 1)', 'the first part of a set-builder is a symbol'),
    ("a set of strings", 'Cls(String)', '{"a", "b"}', 'a set has its elements in a number class'),
    ("elements that have no class in common", 'Cls(String)', '{"a", 1}', 'the elements of a set have one class, not'),
    ("a set-builder over a domain that does not fit the registered name", r'Cls(\CC)', r'{x in \CC | x == 1}', 'name occupied: x is a free parameter in ℝ'),
    ("the name of a set-builder does not leave it", 'Prop', r'member(1, {w in \RR | w == 1}) and w == 1', 'undeclared symbol w'),
    ("a set-builder keeps its domain", r'Cls(\RR)', r'more({x in \QQ | x == 1})', 'no declaration of more accepts'),
    ("sets are not added", r'Cls(\RR)', 'S + S', 'no declaration of hum:+ accepts'),
    ("an embedded declaration in front of a number", r'\RR', r'[{(sym "p") in \RR}] p + 1', 'stands in front of a statement or a set'),
]
SYNTAX = [(r'{x in \RR}', r'write  { x in <Class> | statement }  for a set'), (r'{x in \RR | x == 1', 'missing } in a set'), ('{1, 2', 'missing } in a set')]

def main():
    P, errs = program(HEAD + ''.join(f'bad{chr(97 + k)} in {c} := {t}\n' for k, (_, c, t, _) in enumerate(STATIC)) + 'main in Prop := true')
    found = {}
    for _, w, m in errs: found.setdefault(w, m)
    for k, (what, c, t, part) in enumerate(STATIC):
        got = found.get(f'bad{chr(97 + k)}', '')
        rep(f"static error, {what}:  {t}", part in got, '' if part in got else repr(got))
    rep("... and nothing else in that program is an error", len(found) == len(STATIC), str(sorted(found)))
    for t, part in SYNTAX:
        e = raised(lambda: program(rf'main in Cls(\RR) := {t}'))
        rep(f"syntax error:  {t}", isinstance(e, SyntaxError) and part in str(e), '' if e and part in str(e) else repr(e))

    names = [f'{chr(97 + k // 26)}{chr(97 + k % 26)}' for k in range(len(VALUES))]
    P, errs = program(HEAD + ''.join(f'v{n} in {c} := {t}\n' for n, (c, t, _) in zip(names, VALUES)) + 'main in Prop := true', build=True)
    rep("the test program passes the class checker", not errs, str(errs[:3]))
    if errs: return rep.done()
    for n, (c, t, want) in zip(names, VALUES):
        got = printed(P, 'v' + n)
        rep(f"{t}  ⟶  {want}", got == want, '' if got == want else f'got {got}')

    # ---- a printed set is a set with the same value, in the three notations (Proposition 13.7)
    keep = [l for l in P.spec_text().splitlines() if l and l.split()[0] in P.checker.free]            # the symbols:  x‹D› ≔ (sym "x")
    again = [(n, c, w) for n, (c, t, w) in zip(names, VALUES) if 'Cls' in c and ' p == ' not in w]
    spec, hums = '\n'.join(keep) + '\n', ''
    for n, c, w in again:
        cls = show_type(P.checker.sigs['v' + n][0]).removeprefix('(').removesuffix(')')
        spec += f"s{n} ∶ {cls}\ns{n} ≔ {printed(P, 'v' + n, 'spec')}\nb{n} ∶ {cls}\nb{n} ≔ {layers.bin_to_spec_text(printed(P, 'v' + n, 'bin'), P.doc1).strip()}\n"
        hums += f"h{n} in {c} := {w}\n"
    Q, errs = program([(spec, 'spec'), (hums, 'hum')], build=True)
    rep(f"{len(again)} printed values, in hum, spec and bin, pass the checker again", not errs, str(errs[:2]))
    if not errs:
        bad = [(m + n, got) for n, c, w in again for m in 'hsb' for got in [printed(Q, m + n)] if got != w]
        rep("... and each has the same value, printed the same", not bad, str(bad[:3]))
    return rep.done()

sys.exit(0 if run_big(main) else 1)
