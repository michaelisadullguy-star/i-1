r"""test_params.py -- the declarations of a program (docs/predicates.md §2; docs/spec §13.1, Axioms A22(d) and A31, tests T6 and T26):
every declaration has a definition;  x in D := sym "x"  is a free parameter and occupies its name;  [{(sym "x") in D, …}] φ  declares
one for the statement φ alone;  x in D := unknown "x"  is a placeholder.                          python3 tests/test_params.py

The static errors are checked without building a machine; all the values are in ONE program, so the suite builds four machines."""
import os, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from harness import *
pymo_only('the readers, the checker and the printer')
import output, layers
from classes import DemandError, PlaceholderError
from imo_core import Refused

rep = Report()
I1 = os.path.join(ROOT, 'pymo', 'i1.py')

def program(src, notation='hum', build=False, local=None):
    P = imo.Program()
    for a, b in (local or {}).items(): P.doc1.s2b[a] = b; P.doc1.b2s[b] = a
    for f in imo.PRELUDE: P.add_file(f, trusted=True)
    for text, nt in ([(src, notation)] if isinstance(src, str) else src): P.add_text(text, f't.{nt}.imo', notation=nt)
    errs = P.check(collect=True)
    if build and not errs: P.build()
    return P, errs

def printed(P, name, mode='hum'): return output.Printer(P, mode).show(P.val(name), P.checker.sigs[name][0])
def errors(src, notation='hum'): return [f'{w}: {m}' for _, w, m in program(src, notation)[1]]
def raised(f):
    try: f(); return None
    except Exception as e: return e

OK = '\nmain in Prop := true'
STATIC = [   # (what, program, notation, the number of errors, a part of the first one)
    ("a declaration with no definition", r'x in \RR' + OK, 'hum', 1, 'x is declared and never defined'),
    ("... in the spec notation", 'x ∶ ℝ\nmain ∶ Ω\nmain ≔ (prop ⊤)', 'spec', 1, 'x is declared and never defined'),
    ("... of any class", 'p in Prop' + OK, 'hum', 1, 'p is declared and never defined'),
    ("a name that nothing declares is no free parameter", 'main in Prop := x == 1', 'hum', 1, 'undeclared symbol x'),
    ("sym with the name of something else", r'x in \RR := sym "y"' + OK, 'hum', 1, 'name mismatch: sym takes the literal of the name that is declared:  sym "x"'),
    ("sym with a computed argument", r'x in \RR := sym("x" ++ "")' + OK, 'hum', 1, 'name mismatch'),
    ("a formal name bound to a number class by its value", 'n in Param := sym "x"\n' + r'x in \RR := n' + OK, 'hum', 1, 'name mismatch'),
    ("unknown with the name of something else", r'x in \RR := unknown "y"' + OK, 'hum', 1, 'name mismatch: unknown takes the literal of the name that is declared:  unknown "x"'),
    ("unknown with a computed argument", r'x in \RR := unknown("x" ++ "")' + OK, 'hum', 1, 'name mismatch'),
    ("unknown without an argument", r'f in String -> \ZZ := unknown' + OK, 'hum', 1, 'name mismatch'),
    ("a second definition after sym", r'x in \RR := sym "x"' + '\n' + r'x in \RR := 3' + OK, 'hum', 1, 'name occupied'),
    ("a second definition before sym", r'x in \RR := 3' + '\n' + r'x in \RR := sym "x"' + OK, 'hum', 1, 'name occupied'),
    ("two independent declarations of one name, two classes", r'x in \RR := sym "x"' + '\n' + r'x in \QQ := sym "x"' + OK, 'hum', 1, 'name occupied'),
    ("an embedded declaration over a registered name, a larger domain", r'x in \RR := sym "x"' + '\n' + r'main in Prop := [{(sym "x") in \CC}] x^2 == 6', 'hum', 1, 'name occupied: x is a free parameter in ℝ, which does not contain ℝ[i]'),
    ("... when the registration stands after it", r'main in Prop := [{(sym "x") in \CC}] x^2 == 6' + '\n' + r'x in \RR := sym "x"', 'hum', 1, 'name occupied'),
    ("... without a domain (the universal one is not contained in ℕ)", r'x in \NN := sym "x"' + '\n' + 'main in Prop := [{sym "x"}] x == 6', 'hum', 1, 'name occupied'),
    ("an embedded declaration over a constant of a smaller class", r'x in \QQ := 3' + '\n' + r'main in Prop := [{(sym "x") in \RR}] x == 1', 'hum', 1, 'name occupied: x is defined in ℚ'),
    ("an independent declaration of a library name is its second definition", r'exp in \RR := sym "exp"' + OK, 'hum', 1, 'exp: name occupied'),
    ("an embedded declaration of a library name hides it", r'main in Prop := [{(sym "exp") in \RR}] exp == 1', 'hum', 0, ''),
    ("one name twice in one embedded declaration", r'main in Prop := [{(sym "x") in \RR, (sym "x") in \QQ}] x == 1', 'hum', 1, 'name occupied: the embedded declaration names x twice'),
    ("an embedded declaration in front of a number", r'q in \ZZ := [{(sym "n") in \ZZ}] n + 1' + OK, 'hum', 1, 'stands in front of a statement'),
    ("a name ascribed to a class that is not one of numbers: a free parameter ranges over any class", r'main in Prop := [{(sym "x") in String}] true', 'hum', 0, ''),
    ("a free parameter with parameters", r'f(t) in \QQ := sym "f"' + OK, 'hum', 1, 'a free parameter takes no parameters'),
    ("a free parameter of a function class", r'f(t) in \QQ -> \QQ := sym "f"' + OK, 'hum', 1, 'a free parameter takes no parameters'),
    ("a formal name where a string is wanted (Param is not String)", 'n in Param := sym "x"\ns in String := n' + OK, 'hum', 1, 'name mismatch: sym takes the literal of the name that is declared:  sym "s"'),
    ("a string where a formal name is wanted", 'n in Param := "x"' + OK, 'hum', 1, 'the body has class 𝕊 but Param was declared'),
    ("the embedded name does not leave its statement", r'main in Prop := ([{(sym "x") in \RR}] x == 1) and x == 2', 'hum', 1, 'undeclared symbol x'),
    ("a main whose value needs a free parameter", r'x in \QQ := sym "x"' + '\n' + r'main in \QQ := x * x', 'hum', 1, 'main: its value needs the free parameter x, which has no value'),
    ("... through a definition", r'x in \QQ := sym "x"' + '\n' + r'y in \QQ := x + 1' + '\n' + r'main in \QQ := 2 * y', 'hum', 1, 'the free parameter x'),
    ("... through an ascribed name", r'main in \QQ := ((sym "x") in \QQ) + 1', 'hum', 1, 'the free parameter x'),
]
SYNTAX = [('main in Prop := [{x in \\RR}] x == 1', '[{(sym "x") in <Class>}] statement  for an embedded declaration'), ('main in Prop := [{(sym "x")}] x == 1', '(sym "x") in <Class>'),
          ('main in Prop := [{sym "x" x == 1', 'missing }]'), ('main in Prop := [{sym "x"}]', 'in front of a statement')]

SRC = r'''x in \RR := sym "x"
r in \QQ := sym "r"
c in \ZZ := 5
g in Param := sym "anything at all"
h in Param := sym("a" ++ "b")
later in \NN := unknown "later"
lreal in \RR := unknown "lreal"
lfun in \QQ -> \QQ := unknown "lfun"
lstr in String := unknown "lstr"
usesl in \NN := later + 1
exit(n) in \NN -> \NN := if(n == 0, unknown "exit", n)
s1 in Prop := x^2 == 6
s2 in Prop := r^2 == 6
e1 in Prop := [{(sym "x") in \RR}] x^2 == 6
e2 in Prop := [{(sym "x") in \QQ}] x^2 == 6
e3 in Prop := [{(sym "y") in \CC}] y^2 == -6
e4 in Prop := [{(sym "b") in \RR, (sym "a") in \RR}] a + b == 3 and a - b == 1
e5 in Prop := [{sym "k"}] k^2 == -1
e6 in Prop := [{sym "k"}] k^2 == 6
e7 in Prop := [{(sym "c") in \NN}] c < 3
e8 in Prop := [{(sym "m") in \NN}] m < 3 and m >= 0
e9 in Prop := [{(sym "x") in \RR}] x == 1
e10 in Prop := ([{(sym "x") in \QQ}] x == 1) and x == 1
e11(t) in \ZZ -> Prop := [{(sym "t") in \ZZ}] t == 4
e12(t) in \ZZ -> Prop := [{(sym "u") in \ZZ}] u == t
e13 in List(Prop) := [[{(sym "x") in \ZZ}] x^2 == 4, x > 2, [{(sym "x") in \NN}] x^2 == 4]
e14 in Prop := [{(sym "e") in \QQ, (sym "i") in \QQ}] e == 1 and i == 2
e15 in Prop := [{(sym "x") in \RR}] true or x == 1
e16 in Prop := ((sym "x") in \QQ)^2 == 4
e17 in Prop := [{(sym "x") in \QQ}] forall(x in \QQ |-> x == 1, [1, 1])
occ in \RR -> \RR := x in \RR |-> x
p1 in Prop := later == 1
p2 in Prop := lreal == 1
p3 in Prop := lfun(2) == r
p4 in Prop := true or later == 1
l1 in List(\NN) := [1, exit(2)]
l2 in \NN := exit(0)
q1 in Bool := g == h
q2 in Bool := h == sym "ab"
main in List(Prop) := [e1, e2]
'''
WANT = {'s1': 'x == -sqrt(6) or x == sqrt(6)', 's2': 'false', 'e1': 'x == -sqrt(6) or x == sqrt(6)', 'e2': 'false',
        'e3': 'y == -sqrt(-6) or y == sqrt(-6)', 'e4': 'b == 1 and a == 2', 'e5': 'k == -i or k == i', 'e6': 'false', 'e7': 'c <= 2',
        'e8': 'm <= 2', 'e9': 'x == 1', 'e13': '[x == -2 or x == 2, 2 < x, x == 2]', 'e14': 'e == 1 and i == 2', 'e15': 'true',
        'e16': 'x == -2 or x == 2', 'e17': 'true', 'p4': 'true', 'g': 'anything at all', 'h': 'ab', 'q1': 'false', 'q2': 'true', 'l1': '[1, 2]'}

def main():
    for what, src, nt, n, part in STATIC:
        e = errors(src, nt)
        ok = len(e) == n and part in ''.join(e[:1])
        rep(f"{'static error' if n else 'no error'}: {what}", ok, '' if ok else str(e))
    for src, part in SYNTAX:
        e = raised(lambda: program(src))
        rep(f"syntax error:  {src.split(' := ')[1]}", isinstance(e, SyntaxError) and part in str(e), '' if e and part in str(e) else repr(e))

    P, errs = program(SRC, build=True)
    rep("the test program passes the class checker (a λ over an occupied name is no error)", not errs, str(errs[:3]))
    if errs: return rep.done()
    C = P.checker
    for n, want in WANT.items():
        got = printed(P, n)
        rep(f"{n}:  {next(l for l in SRC.splitlines() if l.startswith((n + ' ', n + '(')))}   ⟶   {want}", got == want, '' if got == want else f'got {got}')

    rep("the free parameters, in declaration order: the registered ones and x‹D› for each embedded name and class; the registered x and the embedded x over ℝ are one symbol",
        list(C.free)[:2] == ['x', 'r'] and 'x‹ℚ›' in C.free and 'x‹ℝ›' not in C.free and list(C.free).index('b‹ℝ›') < list(C.free).index('a‹ℝ›'), str(list(C.free)))
    rep("the domain of an element without one is Code, whose values are the Gaussian integers (domain 4)", C.free.get('k‹Code›') == 4, str(C.free))
    rep("an embedded name hides a parameter of the function it stands in: e11(9) is about the symbol t", output.Printer(P, 'hum').statement(P.val('e11')(done(P.val('c')))) == 't == 4')
    rep("... and other parameters are still seen: e12(c) is  u == 5", output.Printer(P, 'hum').statement(P.val('e12')(done(P.val('c')))) == 'u == 5')
    E = Env(P)
    s = "ab ∑"
    txt = E.call('sym', P.val('h'))
    rep("sym is the identity on codes: sym(h) has the characters of h", printed(P, 'h') == 'ab' and output.Printer(P, 'hum').show(txt, C.sigs['h'][0]) == 'ab')

    for n, h in (('later', 'later'), ('usesl', 'later'), ('lreal', 'lreal'), ('lfun', 'lfun'), ('lstr', 'lstr'), ('l2', 'exit')):
        e = raised(lambda: printed(P, n) if n not in ('lreal', 'lfun') else P.val(n))
        rep(f"a placeholder that is demanded ({n}): {h} unknown", isinstance(e, PlaceholderError) and str(e) == f'{h} unknown', repr(e))
    for n, h in (('p1', 'later'), ('p2', 'lreal'), ('p3', 'lfun')):
        e = raised(lambda: printed(P, n))
        rep(f"... inside a statement ({n}): {h} unknown", isinstance(e, (PlaceholderError, Refused)) and str(e) == f'{h} unknown', repr(e))
    e = raised(lambda: P.val('r'))
    rep("the value of a free parameter cannot be demanded, and it is not a placeholder", isinstance(e, DemandError) and not isinstance(e, PlaceholderError) and str(e).startswith('r is a free parameter'), repr(e))

    # ---- the printed statement is a statement with the same value (Proposition 13.7), in the three notations
    names = [n for n in WANT if n[0] in 'se' and n != 'e13']
    decls = [l for l in SRC.splitlines() if l.split()[0] in ('x', 'r')]
    spec = [(P.spec_text(), 'spec')]
    more = ''.join(f"again{n} ∶ Ω\nagain{n} ≔ {t}\n".replace('1', '₁').replace(f'≔ {t}'.replace('1', '₁'), f'≔ {t}') for n in names for t in [printed(P, n, 'spec')])
    binm = ''.join(f"bagain{n} ∶ Ω\n".replace('1', '₁') + f"bagain{n} ≔ ".replace('1', '₁') + f"(deᴷ (↓ᶻ {printed(P, n, 'bin')}))\n" for n in names)
    keep = '\n'.join(l for l in P.spec_text().splitlines() if l.split()[0] in C.free)
    Q, errs = program([(keep + '\n' + more + binm, 'spec')], build=True)
    rep("the spec text of the free parameters (x‹D› ≔ (sym \"x\")) and the printed statements pass the checker", not errs, str(errs[:2]))
    if not errs:
        bad = [(n, m) for n in names for m in ('again', 'bagain') if printed(Q, (m + n).replace('1', '₁')) != WANT[n]]
        rep(f"{len(names)} printed statements, spec and bin, read back as the same statement", not bad, str(bad))
    hum = '\n'.join([r'x in \RR := sym "x"'] + [f'y{k} in Prop := {WANT[n]}' for k, n in enumerate(('s1', 'e9'))])
    R_, errs = program(hum, build=True)
    rep("printing a printed statement again returns it (hum)", not errs and [printed(R_, 'y0'), printed(R_, 'y1')] == [WANT['s1'], WANT['e9']], str(errs[:1]))

    # ---- the command line: translate to bin and back, the messages and the exit status
    small = 'x in \\RR := sym "x"\nmain in List(Prop) := [x^2 == 6, [{(sym "x") in \\QQ}] x^2 == 4]\n'
    with tempfile.TemporaryDirectory() as d:
        def write(name, text): open(os.path.join(d, name), 'w', encoding='utf-8').write(text); return os.path.join(d, name)
        def i1(*a): r = subprocess.run([sys.executable, I1, *a], capture_output=True, text=True, timeout=300); return r.returncode, r.stdout, r.stderr
        f = write('a.hum.imo', small)
        T, errs = program(small)
        body, table = T.bin_text(), T.local_table()
        b = write('b.bin.imo', body); write('b.sbl', table)
        ph = write('p.hum.imo', 'x in \\NN := unknown "x"\nmain in \\NN := x + 1\n')
        import concurrent.futures as cf
        with cf.ThreadPoolExecutor(3) as ex: ra, rb, rp = ex.map(lambda a: i1(*a), [('run', f), ('run', b, '--out', 'hum'), ('run', ph)])
        rep("i1.py run prints both statements", ra == (0, '[x == -sqrt(6) or x == sqrt(6), x == -2 or x == 2]\n', ''), str(ra))
        rep("... and the same program in pure binary prints the same", rb == ra and set(body) <= set('10.() \n'), str(rb))
        rep("i1.py run: a demanded placeholder writes  x unknown  to the standard error, nothing to the output, and exits with status 1", rp == (1, '', 'x unknown\n'), str(rp))
    return rep.done()

sys.exit(0 if run_big(main) else 1)
