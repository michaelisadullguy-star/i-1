r"""test_spec.py -- the test obligations T1–T30 of the specification (docs/spec, section 18.2), on every core, through the command line.

  python3 tests/test_spec.py                          all parts on Pymo (tens of minutes: every program is a process of its own)
  python3 tests/test_spec.py --core rustimo           the same on Rustimo (a few minutes); also cimo, compimo
  python3 tests/test_spec.py --part cases,core        only these parts;  --only sets,labels  only these files of cases

The parts:
  cases    the files tests/spec/*.txt: one main in a line, with its output, its messages and its exit status         T1, T4–T11, T16–T24, T26, T27, T30
  codes    the algorithms on codes against integers of Python                                                        T2, T12
  classes  which codes a class has, in the order of their positions, and their values, against a model in Python     T3, T17, T28
  records  the codes of values of numbers, texts, sets, mappings, sums, pure sets, against the same model            T3, T4, T5
  hf       the 65 536 pure sets of rank at most 4 have different codes, those of the model                            T5
  tower    the paths between the number classes                                                                      T3 (E3, E4), T19
  factors  factorisations of Gaussian integers against a model                                                        T22
  orders   the reduced forms of subspaces, ideals and factorised polynomials for reordered input                      T24
  core     random statements of the decision core: the printed normal form has the truth of the statement            T25
  erasure  random programs with labels against a reference that carries every guard of every value (Theorem 7.8)      T7
  runs     the settings of a run, the exit statuses, bounds, divergence: tests/spec/runs.txt                         T8, T13, T14, T16
  notations  a program translated to the spec and the binary notation prints what the original prints; the spec output of a program,
           as the main of the same program, prints the same (a sample of the cases; --all takes every one)              T8 (Invariants M4, M6)
  traces   every state of a trace is a program with the result of the original                                       T15
  guide    the programs of docs/foundation.md print what the text under them says
  names    the symbol codes of a release do not change; the content hash of the all-binary prelude (A22(b))                                                                T29
The agreement of the cores (T11, T29) is what the parts say together: every core has to give the same outputs."""
import concurrent.futures as cf, hashlib, itertools, json, os, random, re, subprocess, sys, tempfile
from fractions import Fraction as F
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from harness import *
from base_b import numeral
import specmodel as M

SPEC = os.path.join(HERE, 'spec')
SLOW = CORE == 'pymo'
def option(name):
    return sys.argv[sys.argv.index(name) + 1].split(',') if name in sys.argv else None
PARTS, ONLY = option('--part'), option('--only')
TIMEOUT = int(os.environ.get('SPEC_TIMEOUT') or {'pymo': 600, 'cimo': 300}.get(CORE, 120))
JOBS = min(4, os.cpu_count() or 1)
rep = Report()
tmp = tempfile.TemporaryDirectory(); count = itertools.count()


def limits():
    import resource
    hard = resource.getrlimit(resource.RLIMIT_AS)[1]
    if hard == resource.RLIM_INFINITY or hard > 6 << 30: resource.setrlimit(resource.RLIMIT_AS, (6 << 30, 6 << 30))
    resource.setrlimit(resource.RLIMIT_STACK, (resource.getrlimit(resource.RLIMIT_STACK)[1],) * 2)


def run(source, *options, name='t.hum.imo', timeout=TIMEOUT):
    """run a program text; (output, messages, exit status), the name of the file and of the core left out of the messages"""
    d = os.path.join(tmp.name, str(next(count))); os.makedirs(d); f = os.path.join(d, name)
    with open(f, 'w', encoding='utf-8') as h: h.write(source)
    return run_file(f, *options, timeout=timeout)


def run_file(f, *options, timeout=TIMEOUT, command=None):
    try: p = subprocess.run((command or cli()) + ['run', f, *options], capture_output=True, timeout=timeout, preexec_fn=limits)
    except subprocess.TimeoutExpired: return '', 'TIMEOUT', -1
    err = p.stderr.decode('utf-8', 'replace').strip()
    err = re.sub(r'(?m)^(pymo|i1|rustimo|compimo|cimo): ', '', err)
    err = err.replace(os.path.dirname(f) + '/', '')
    out = p.stdout.decode('utf-8', 'surrogatepass').replace(f'error in {os.path.basename(f)}: ', '')
    return out, err.replace(f'error in {os.path.basename(f)}: ', ''), p.returncode


def pool(f, xs):
    with cf.ThreadPoolExecutor(JOBS) as ex: yield from ex.map(f, xs)


def report(label, total, bad):
    """one line for a batch of checks, and the first wrong ones"""
    rep(f'{label}: {total - len(bad)} of {total}', not bad)
    for b in bad[:int(os.environ.get('SPEC_SHOW') or 6)]: print('      ' + str(b).replace('\n', '\n      ')[:900])


# ------------------------------------------------------------ the cases
def fields(l):
    """a line of a file of cases: class ## expression ## output ## options ## definitions;  and the text of the definitions"""
    p = [x.strip() for x in l.split('##')] + [''] * 3
    return p, ''.join(x.strip() + '\n' for x in p[4].split(';;')) if p[4] else ''


def cases():
    for f in sorted(os.listdir(SPEC)):
        if not f.endswith('.txt') or f == 'runs.txt' or (ONLY and f[:-4] not in ONLY): continue
        with open(os.path.join(SPEC, f), encoding='utf-8') as h: ls = [l.rstrip('\n') for l in h if l.strip() and not l.startswith('# ')]
        def one(l):
            p, defs = fields(l)
            out, err, rc = run(f'{defs}main in {p[0]} := {p[1]}\n', *p[3].split())
            got = out.rstrip('\n')
            if err: got += (' ' if got else '') + '!' + err
            if rc: got += f' [{rc}]'
            got = got.replace('\n', ' / ').strip()
            return None if got == p[2].replace('!rustimo: ', '!') else f'{p[0]} := {p[1]}  {p[3]}  {p[4]}\n   got  {got}\n   want {p[2]}'
        report(f'cases {f[:-4]}', len(ls), [r for r in pool(one, ls) if r])


# ------------------------------------------------------------ codes
def in_lists(tests, kind, what, defs=''):
    """tests: (expression, the text its element shall print); one program for each batch, a list of class List(kind)"""
    n = 8 if SLOW else 16; batches = [tests[i::n] for i in range(n)]; bad = []
    def one(ts):
        if not ts: return []
        out, err, rc = run(f'{defs}main in List(String) := [' + ',\n '.join(e for e, _ in ts) + ']\n')
        try: got = json.loads(out)
        except ValueError: got = []
        if len(got) != len(ts): return [f'{rc} {out[:300]} {err[:300]}']
        return [f'{e}: {g}, not {w}' for (e, w), g in zip(ts, got) if g != w]
    for r in pool(one, batches): bad += r
    report(what, len(tests), bad)


def codes():
    R = random.Random(3); q = lambda w: f'code "{w}"'
    T = lambda e: f'code_text({e})'; B = lambda e: f'ifstr({e})'; tf = lambda b: 'T' if b else 'F'
    small = [M.at(n) for n in range(24)]; big = [M.at(R.getrandbits(R.randint(3, 26))) for _ in range(20 if SLOW else 60)]
    U = []
    for x in small + big:
        z = M.val(x); c = f'({q(x)})'; n = int(x, 2)
        U += [(T(f'code_neg{c}'), M.num((-z[0], -z[1]))), (T(f'code_conj{c}'), M.num((z[0], -z[1]))), (T(f'code_norm{c}'), M.num((z[0]**2 + z[1]**2, 0))),
              (T(f'code_re{c}'), M.num((z[0], 0))), (T(f'code_im{c}'), M.num((z[1], 0))), (B(f'code_real{c}'), tf(z[1] == 0)),
              (B(f'code_natural{c}'), tf(z[1] == 0 and z[0] >= 0)), (T(f'code_assoc{c}'), M.num(M.assoc(z))), (f'dec(code_pos{c})', str(n)),
              (T(f'code_at({n})'), x), (f'dec(code_len{c})', str(len(x))), (T(f'code_next{c}'), M.at(n + 1)), (T(f'code_block{c}'), M.block(x)),
              (B(f'code_is_join{c}'), tf(M.blocks(x) is not None)), (T(f'code_fst{c}'), M.split(x)[0]), (T(f'code_snd{c}'), M.split(x)[1])]
    pairs = [(x, y) for x in small[:12] for y in small[:12]] + [(R.choice(small + big), R.choice(small + big)) for _ in range(40 if SLOW else 120)]
    for x, y in pairs:
        z, w = M.val(x), M.val(y); f = lambda n: f'{n}({q(x)}, {q(y)})'; a, b = int(x, 2), int(y, 2)
        U += [(T(f('code_add')), M.num((z[0] + w[0], z[1] + w[1]))), (T(f('code_sub')), M.num(M.sub(z, w))), (T(f('code_mul')), M.num(M.mul(z, w))),
              (T(f('code_pair')), M.pair(x, y)), (T(f('code_quo')), M.num(M.quo(z, w))), (T(f('code_rem')), M.num(M.rem(z, w))),
              (T(f('code_gcd')), M.num(M.gcd(z, w))), (T(f('code_and')), M.at(a & b)), (T(f('code_or')), M.at(a | b)), (T(f('code_xor')), M.at(a ^ b)),
              (T(f('code_minus')), M.at(a & ~b)), (B(f('code_lt')), tf(a < b))]
    for _ in range(40):
        ws = [R.choice(small + big[:20]) for _ in range(R.randint(0, 4))]; L = '[' + ', '.join(map(q, ws)) + ']'
        U += [(T(f'code_join({L})'), M.join(ws)), (f'concat(map(code_text, code_split(code_join({L}))))', ''.join(ws))]
    in_lists(U, 'String', 'the algorithms on codes', 'ifstr(b) in Bool -> String := if(b, "T", "F")\n')


# ------------------------------------------------------------ classes
def classes():
    B, N, Z = M.boolean, M.natural, M.integer
    trees = 'data Shape = Point | Disc(\\NN) | Box(\\NN, Bool)\ndata Rose = Rose(\\NN, List(Rose))\ndata Flag = Red | Green | Blue\n'
    C = [(r'\NN', N, 3000), (r'\ZZ', Z, 3000), ('Bool', B, 50), ('Code', M.code, 300), (r'List(\NN)', M.lists(N), 6000), (r'List(List(\NN))', M.lists(M.lists(N)), 6000),
         (r'Set(\NN)', M.sets(N), 6000), ('Set(Bool)', M.sets(B), 6000), (r'Pair(\NN, Bool)', M.pairs(N, B), 3000), (r'Pair(Bool, \ZZ)', M.pairs(B, Z), 3000),
         (r'Sum(\NN, Bool)', M.sums(N, B), 3000), (r'Sum(\ZZ, List(Bool))', M.sums(Z, M.lists(B)), 3000), (r'Map(\NN, \NN)', M.maps(N, N), 6000),
         ('Map(Bool, Bool)', M.maps(B, B), 6000), ('HF', M.pure, 6000), ('Bits', M.bits, 300), ('Zmod(7)', M.zmod(7), 900),
         ('Set(Pair(Bool, Bool))', M.sets(M.pairs(B, B)), 6000), ('List(Set(Bool))', M.lists(M.sets(B)), 6000),
         ('Shape', M.data([('Point', []), ('Disc', [N]), ('Box', [N, B])]), 6000), ('Rose', M.rose, 6000), ('Flag', M.data([('Red', []), ('Green', []), ('Blue', [])]), 6000)]
    def one(t):
        c, f, n = t
        if SLOW: n //= 6
        ws = []
        for p in range(n + 1):
            try: ws.append((M.at(p), f(M.at(p))))
            except M.No: pass
        src = trees + f'es in List({c}) := all_elements({n})\nmain in Pair(List({c}), List(String)) := pair(es, map(x in {c} |-> code_text(code_of_value(x)), es))\n'
        out, err, rc = run(src)
        want = 'pair([' + ', '.join(v for _, v in ws) + '], [' + ', '.join(f'"{w}"' for w, _ in ws) + '])'
        got = out.strip()
        if got == want: return None
        k = next((i for i in range(min(len(want), len(got))) if want[i] != got[i]), min(len(want), len(got)))
        return f'{c} up to {n}: got …{got[max(0, k - 60):k + 80]}  want …{want[max(0, k - 60):k + 80]}  {err[:200]}'
    report('the codes of a class and their values', len(C), [r for r in pool(one, C) if r])


def code_batches(what, tests, n):
    """tests: (class, expression, the code of its value)"""
    def one(ts):
        src = 'l0 in List(Code) := []\n' + ''.join(f'v{k} in {c} := {e}\n' for k, (c, e, _) in enumerate(ts))
        out, err, rc = run(src + 'main in List(String) := [' + ', '.join(f'code_text(code_of_value(v{k}))' for k in range(len(ts))) + ']\n')
        try: got = json.loads(out)
        except ValueError: got = []
        if len(got) != len(ts): return [f'{rc} {out[:300]} {err[:400]}']
        return [f'{c} := {e}: {g}, not {w}' for (c, e, w), g in zip(ts, got) if g != w]
    bad = []
    for r in pool(one, [tests[i::n] for i in range(n)]): bad += r
    report(what, len(tests), bad)


def records():
    R = random.Random(5); T = []; cz = lambda a, b=0: M.num((a, b)); par = lambda s: f'({s})'
    rq = lambda: F(R.randint(-9, 9), R.randint(1, 9)); rs = lambda: ''.join(R.choice('abzé"\\😀') for _ in range(R.randint(0, 3)))
    lit = lambda s: '"' + s.replace('\\', '\\\\').replace('"', '\\"') + '"'; sq = lambda q: str(q)
    for _ in range(4 if SLOW else 12):
        n = R.randint(0, 500); z = R.randint(-300, 300); q = rq(); q2 = rq(); s = rs()
        T += [(r'\NN', str(n), cz(n)), (r'\ZZ', par(z), cz(z)), (r'\QQ', par(sq(q)), M.rational(q)), (r'\Q', f'(({q}) + ({q2})*i)', M.rational(q, q2)),
              ('String', lit(s), M.text(s)), (r'\Z', f'(({z}) + {n}*i)', cz(z, n))]
        l = [R.randint(0, 30) for _ in range(R.randint(0, 5))]; ls = [rs() for _ in range(R.randint(0, 3))]
        T += [(r'List(\NN)', str(l), M.join([cz(k) for k in l])), (r'Set(\NN)', '{' + ', '.join(map(str, l)) + '}', M.finite([cz(k) for k in l])),
              ('Set(String)', '{' + ', '.join(map(lit, ls)) + '}', M.finite(map(M.text, ls))), (r'Pair(\NN, String)', f'pair({n}, {lit(s)})', M.pair(cz(n), M.text(s))),
              (r'Sum(\NN, String)', f'inl({n})', M.pair('0', cz(n))), (r'Sum(\NN, String)', f'inr({lit(s)})', M.pair('1', M.text(s)))]
        m = {R.randint(0, 9): rs() for _ in range(R.randint(1, 4))}
        T.append((r'Map(\NN, String)', '{' + ', '.join(f'{k} |-> {lit(v)}' for k, v in m.items()) + '}', M.finite([M.pair(cz(k), M.text(v)) for k, v in m.items()])))
        A = {R.randint(0, 12) for _ in range(4)}; B = {R.randint(0, 12) for _ in range(4)}; st = lambda X: '({' + ', '.join(map(str, X)) + r'} in Set(\NN))'
        for f, g in (('union', A | B), ('inter', A & B), ('setminus', A - B)): T.append((r'Set(\NN)', f'{f}({st(A)}, {st(B)})', M.finite([cz(k) for k in g])))
        a3 = sorted(A)[:3]
        T.append((r'Set(Set(\NN))', f'set_power({st(a3)})', M.finite([M.finite([cz(k) for k in c]) for r in range(len(a3) + 1) for c in itertools.combinations(a3, r)])))
    r3 = M.rank(3); numerals = []
    for x in r3 + [frozenset(R.sample(r3, R.randint(0, 6))) for _ in range(15)]: T.append(('HF', M.pure_text(x), M.pure_code(x)))
    for k in range(8): T.append(('HF', f'hf_ordinal({k})', M.finite(numerals))); numerals.append(M.finite(numerals))      # Example 8.2
    code_batches('the codes of values', T, 12)


def hf():
    sets = M.rank(3); A, B = sets[:12], sets[12:]; pick = lambda xs, k: frozenset(x for i, x in enumerate(xs) if k >> i & 1)
    every = set()
    def one(k):
        s = pick(B, k)
        src = f'A in List(HF) := [{", ".join("(" + M.pure_text(x) + " in HF)" for x in A)}]\nS in HF := {M.pure_text(s)}\n' \
              'grow(x, ls) in HF -> List(HF) -> List(HF) := ls ++ map(s in HF |-> hf_set([x] ++ hf_members(s)), ls)\n' \
              'subsets(l) in List(HF) -> List(HF) := foldr(grow, [S], l)\n' \
              'main in List(String) := map(s in HF |-> code_text(code_of_value(s)), subsets(A))\n'
        out, err, rc = run(src)
        try: got = set(json.loads(out))
        except ValueError: return f'{rc} {out[:200]} {err[:300]}'
        want = {M.pure_code(s | pick(A, j)) for j in range(1 << len(A))}
        every.update(got)
        return None if got == want else f'chunk {k}: {len(got)} codes, {len(got ^ want)} of them not those of the model'
    ks = range(0, 16, 8) if SLOW else range(16)
    bad = [r for r in pool(one, ks) if r]
    rep(f'pure sets of rank at most 4: {len(every)} different codes', not bad and len(every) == len(ks) * 4096)
    for b in bad[:4]: print('      ' + b)


def tower():
    paths = {r'\NN': [r'\ZZ', r'\QQ', r'\Q', r'\Z'], r'\ZZ': [r'\QQ', r'\Q', r'\Z'], r'\Z': [r'\Q'], r'\QQ': [r'\Q']}
    T = []
    for a, bs in paths.items():
        for x in {r'\NN': ['0', '7', '100'], r'\ZZ': ['(-5)', '12'], r'\Z': ['(3 - 2*i)'], r'\QQ': ['(-7/3)', '1/2']}[a]:
            for b in bs: T.append((b, f'({x} in {a})', b, x))
            for b in bs:
                for c in paths.get(b, []): T.append((c, f'(({x} in {a}) in {b})', c, x))
    U = [(f'ifstr((({e}) in {b}) != ({x} in {c}))', 'T') for b, e, c, x in T]
    for f in ('List', 'Set'):
        wrap = (lambda x: f'[{x}]') if f == 'List' else (lambda x: '{' + x + '}')
        for a, bs in paths.items():
            if f == 'Set' and a != r'\NN': continue                      # a set of numbers with braces is a Cls; ascribe the finite class
            for b in bs: U.append((f'ifstr((({wrap("7")} in {f}({a})) in {f}({b})) != ({wrap("7")} in {f}({b})))', 'T'))
    in_lists(U, 'String', 'the paths of the numeric tower', 'ifstr(b) in Bool -> String := if(b, "T", "F")\n')
    # an operation before an embedding and after it (E4); a relation on both sides
    R = random.Random(3); V = []; q = lambda: f'({R.randint(-9, 9)}/{R.randint(1, 7)})'
    some = {r'\NN': lambda: str(R.randint(0, 40)), r'\ZZ': lambda: f'({R.randint(-40, 40)})', r'\QQ': q, r'\Z': lambda: f'({R.randint(-9, 9)} + {R.randint(-9, 9)}*i)', r'\Q': lambda: f'({q()} + {q()}*i)'}
    ops = {r'\NN': ['+', '*'], r'\ZZ': ['+', '*', '-'], r'\Z': ['+', '*', '-'], r'\QQ': ['+', '*', '-', '/'], r'\Q': ['+', '*', '-', '/']}
    for a, bs in paths.items():
        for b in bs:
            for op in ops[a] * (1 if SLOW else 4):
                x, y = some[a](), some[a]()
                V.append((f'ifstr(((({x} in {a}) {op} ({y} in {a})) in {b}) != (({x} in {b}) {op} ({y} in {b})))', 'T'))
            for op in ['==', '/='] + (['<', '<=', '>', '>='] if a != r'\Z' and b in (r'\ZZ', r'\QQ') else []):
                x, y = some[a](), some[a]()
                V.append((f'ifstr((({x} in {a}) {op} ({y} in {a})) == (({x} in {b}) {op} ({y} in {b})))', 'T'))
    in_lists(V, 'String', 'operations and relations commute with the embeddings', 'ifstr(b) in Bool -> String := if(b, "T", "F")\n')


def orders():
    """the reduced form of a subspace, of an ideal and of a factorised polynomial does not depend on the order of the input"""
    R = random.Random(5); n = 4 if SLOW else 24; T = []
    vec = lambda vs: '[' + ', '.join('[' + ', '.join(map(str, v)) + ']' for v in vs) + ']'
    for _ in range(n):
        vs = [[R.randint(-3, 3) for _ in range(4)] for _ in range(R.randint(1, 3))]; ws = [list(v) for v in vs]
        for _ in range(4):                                            # elementary changes: the span stays
            i, j = R.randrange(len(ws)), R.randrange(len(ws)); c = R.choice([-2, -1, 1, 2, F(1, 2)])
            ws[i] = [c * x for x in ws[i]] if i == j else [x + c * y for x, y in zip(ws[i], ws[j])]
        R.shuffle(ws); T.append((f'ifstr((subspace({vec(vs)}) in Sub(4, \\QQ)) != subspace({vec(ws)}))', 'T'))
    term = lambda c, e: f'pair({c}, [{e[0]}, {e[1]}])'
    show = lambda ps: '[' + ', '.join('[' + ', '.join(term(c, e) for e, c in p.items() if c) + ']' for p in ps) + ']'
    def plus(p, q, c, m):                                             # p + c·xᵐ·q
        r = dict(p)
        for e, d in q.items(): k = (e[0] + m[0], e[1] + m[1]); r[k] = r.get(k, 0) + c * d
        return r
    for k in range(n // 2):
        ps = [{(R.randint(0, 2), R.randint(0, 1)): R.choice([-2, -1, 1, 1, 2, 3]) for _ in range(R.randint(1, 3))} for _ in range(R.randint(1, 3))]; qs = [dict(p) for p in ps]
        if len(qs) > 1: i, j = R.sample(range(len(qs)), 2); qs[i] = plus(qs[i], qs[j], R.choice([-1, 1, 2]), (R.randint(0, 1), R.randint(0, 1)))
        R.shuffle(qs); T.append((f'ifstr((ideal({show(ps)}) in Ideal({k % 3})) != ideal({show([q for q in qs if any(q.values())])}))', 'T'))
    irreducible = ['[1, 1]', '[0, 1]', '[i, 1]', '[-1/2, 1]', '[1 + i, 1]', '[-2, 0, 1]', '[-3, 0, 1]', '[1, 1, 1]', '[-2, 0, 0, 1]']
    for _ in range(n):
        fs = [R.choice(irreducible) for _ in range(R.randint(1, 4))]; gs = R.sample(fs, len(fs)); c = R.choice(['3', '-1/2', 'i'])
        prod = lambda fs: f'(polynomial([{c}]) * ' + ' * '.join(f'polynomial({f})' for f in fs) + ')'
        T.append((f'ifstr((poly_factorisation({prod(fs)}) in Pair(\\Q, List(Pair(Poly(\\Q), \\NN)))) != poly_factorisation({prod(gs)}))', 'T'))
        T.append((f'show(poly_factorisation({prod(fs)}) in Pair(\\Q, List(Pair(Poly(\\Q), \\NN))))', (c, sorted(set((f, fs.count(f)) for f in fs)))))
    text = [t for t in T if t[1] == 'T']
    in_lists(text, 'String', 'subspaces, ideals and factorisations do not depend on the order of the input', 'ifstr(b) in Bool -> String := if(b, "T", "F")\n')
    def one(t):
        out, err, rc = run('main in Pair(\\Q, List(Pair(Poly(\\Q), \\NN))) := ' + t[0][5:t[0].index(' in Pair')] + '\n')
        got = re.match(r'pair\((.*?), \[', out.strip()); fs = sorted((f, int(k)) for f, k in re.findall(r'pair\(polynomial\((\[.*?\])\), (\d+)\)', out))
        degrees = [f.count(',') for f, _ in re.findall(r'pair\(polynomial\((\[.*?\])\), (\d+)\)', out)]
        return None if got and (got[1], fs) == t[1] and degrees == sorted(degrees) else f'{t[0]}: {out} {err}, not {t[1]}'
    models = [t for t in T if t[1] != 'T']
    report('the factors of products of irreducible polynomials', len(models), [r for r in pool(one, models) if r])


def factors():
    n = 40 if SLOW else 200; zs = [(a, b) for a in range(-15, 16) for b in range(-15, 16) if 0 < a * a + b * b <= n]
    s = lambda z: f'(({z[0]}) + ({z[1]})*i)'
    code_batches(f'factorisations up to the norm {n}', [('Fact', f'factorisation({s(z)})', M.factorisation(z)) for z in zs], 8)
    code_batches('… multiplied back', [(r'\Z', f'fact_value(factorisation({s(z)}))', M.num(z)) for z in zs], 8)


# ------------------------------------------------------------ the decision core
def core():
    R = random.Random(7); n = 24 if SLOW else 120
    def atom(vs): return ' + '.join(f'{R.choice([1, 1, 2, -1, -2, 3])}*{v}' for v in R.sample(vs, R.randint(1, len(vs)))) + f" {R.choice(['<', '<=', '>', '>=', '==', '/='])} {R.randint(-3, 3)}"
    def form(d, vs):
        if d == 0: return atom(vs)
        k = R.choice(['and', 'or', 'and', 'or', 'not', 'implies'])
        return f'not ({form(d - 1, vs)})' if k == 'not' else f'(({form(d - 1, vs)}) {k} ({form(d - 1, vs)}))'
    S = [(i, i % 3 == 2, form(R.randint(1, 2), ['x', 'y', 'z'] if i % 3 == 2 else ['x', 'y']), R.choice(['exists', 'forall'])) for i in range(n)]
    grid = [F(k, 2) for k in range(-7, 8)]; zs = [F(k, 12) for k in range(-300, 301)]       # fine enough for the coefficients above
    def one(t):
        i, q, f, qu = t; stm = f'{qu} z in \\QQ . {f}' if q else f
        out, err, rc = run('x in \\QQ := sym "x"\ny in \\QQ := sym "y"\nmain in Pair(Prop, Pair(Verdict, Verdict)) := pair(' + stm + ', verdict_pair(' + stm + '))\n')
        o = out.strip()
        m = re.fullmatch(r'pair\((.*), pair\((true|false), (true|false)\)\)', o)
        if rc or not m or 'z' in m.group(1): return f'{stm}: {o} {err}'
        a, b = M.statement(f), M.statement(m.group(1)); seen = set()
        for x, y in random.Random(i).sample(list(itertools.product(grid, grid)), 25 if q else 225):
            e = {'F': F, 'x': x, 'y': y}
            va = bool((any if qu == 'exists' else all)(eval(a, {**e, 'z': z}) for z in zs) if q else eval(a, e))
            if va != bool(eval(b, e)): return f'{stm}: {o}, differs at x = {x}, y = {y}'
            seen.add(va)
        # the pair (always true, sometimes true): (T, T), (F, T) or (F, F), decided
        if m.group(2) == 'true' and False in seen or m.group(3) == 'false' and True in seen: return f'{stm}: the pair {o} is refuted by a point'
        return None
    report('random statements of the core', n, [r for r in pool(one, S) if r])
    ground = [form(2, ['x', 'y']) for _ in range(n)]; T = []
    for f in ground:
        x, y = F(R.randint(-6, 6), R.randint(1, 3)), F(R.randint(-6, 6), R.randint(1, 3))
        g = re.sub(r'\bx\b', f'({x})', re.sub(r'\by\b', f'({y})', f)); T.append((f'ifstr({g})', 'T' if eval(M.statement(f), {'F': F, 'x': x, 'y': y}) else 'F'))
    in_lists(T, 'String', 'closed statements', 'ifstr(b) in Bool -> String := if(b, "T", "F")\n')


# ------------------------------------------------------------ erasure (T7, Theorem 7.8)
LABELS = """Even in Cls(\\NN) := {n in \\NN | n mod 2 == 0}
Square in Cls(\\NN) := {n in \\NN | exists a in \\NN within 600 . a*a == n}
Other in Cls(\\NN) := {n in \\NN | forall a in \\NN within 600 . a*a /= n}
f(x) in Square -> Even := x + x
"""
class Err(Exception): pass


def erasure():
    """random programs with labels.  A reference carries the whole label of every value: the guards that it has passed, each with the code it was asked at.
    A core carries one bit.  The codes, the bits and the failures agree"""
    R = random.Random(11); roots = [a for a in range(200) if M.pos(M.num((a, 0))) <= 600]; squares = {a * a for a in roots}
    guard = {'Even': lambda n: 'FT'[n % 2 == 0], 'Square': lambda n: 'UT'[n in squares], 'Other': lambda n: 'UF'[n in squares], r'\NN': lambda n: 'T'}
    def ascribe(v, S):
        if guard[S](v[0]) == 'F': raise Err
        return v[0], v[1] + [(S, v[0])]
    bit = lambda v: 'U' if any(guard[S](n) == 'U' for S, n in v[1]) else 'T'
    def expr(d):
        """(the text, the function that computes the labelled value)"""
        if d == 0:
            k = R.choice([0, 1, 1, 2, 3, 4, 4, 5, 6, 9, 16]); return str(k), lambda: (k, [])
        a, x = expr(d - 1); op = R.choice(['+', '+', '*', 'in', 'in', 'in', 'in', 'f', '!', '?', '!?', 'if'])
        if op in '+*':
            b, y = expr(R.randint(0, d - 1))
            def both(): u, v = x(), y(); return (u[0] + v[0] if op == '+' else u[0] * v[0]), u[1] + v[1]
            return f'({a} {op} {b})', both
        if op == 'in': S = R.choice(['Even', 'Square', 'Square', 'Other']); return f'({a} in {S})', lambda: ascribe(x(), S)
        if op == 'f':
            def call(): u = ascribe(x(), 'Square'); return ascribe((2 * u[0], u[1]), 'Even')
            return f'f({a})', call
        if op == '!':
            def sure():
                v = x()
                if bit(v) == 'U': raise Err
                return v
            return f'(! {a})', sure
        if op == '?': return f'((? {a}) in \\NN)', lambda: ascribe(x(), r'\NN')
        if op == '!?': return f'((!? {a}) in \\NN)', lambda: (x()[0], [])
        (b, y), (c, z), k = expr(R.randint(0, d - 1)), expr(R.randint(0, d - 1)), R.randint(0, 9)
        def choose(): u = x(); v = (y if u[0] <= k else z)(); return v[0], u[1] + v[1]
        return f'if({a} <= {k}, {b}, {c})', choose
    T = [expr(R.randint(1, 4)) for _ in range(24 if SLOW else 160)]
    def one(t):
        text, value = t
        try: v = value(); want = (str(v[0]), 'certified: ' + bit(v), 0)
        except Err: want = ('', None, 1)
        out, err, rc = run(LABELS + 'main in \\NN := ' + text + '\n', '--verdict')
        got = (out.strip(), err if rc == 0 else None, rc)
        return None if got == want else f'{text}: {got} {err}, not {want}'
    report('random programs with labels', len(T), [r for r in pool(one, T) if r])


# ------------------------------------------------------------ runs
def runs():
    with open(os.path.join(SPEC, 'runs.txt'), encoding='utf-8') as h: blocks = re.split(r'(?m)^\$ ', h.read())[1:]
    def one(b):
        head, want = b.split('\n', 1); w = head.split()
        out, err, rc = run_file(os.path.join(SPEC, 'programs', w[0]), *w[1:])
        got = (out + (err + '\n' if err else '') + f'[{rc}]\n')
        return None if got == want else f'{head}\n   got  {got!r}\n   want {want!r}'
    report('settings and exit statuses', len(blocks), [r for r in pool(one, blocks) if r])


def traces():
    progs = [f for f in sorted(os.listdir(os.path.join(SPEC, 'programs'))) if not f.startswith(('loop', 'system_t5'))]
    extra = ['main in \\NN := 2 + 3 * 4\n', 'f(n) in \\NN -> \\NN := if(n == 0, 1, n * f(n - 1))\nmain in \\NN := f(6)\n', 'main in Set(\\NN) := union({1, 2}, {2, 5})\n',
             'x in \\RR := sym "x"\nmain in Prop := x^2 == 4\n', 'main in List(\\NN) := map(n in \\NN |-> n^2, [1, 2, 3])\n', 'm in Map(\\NN, \\NN) := {1 |-> 2}\nmain in \\NN := m(3)\n']
    def one(t):
        name, text = t; want = run(text, name=name); d = os.path.join(tmp.name, f'trace{next(count)}')
        writer = run(text, '--trace', d, name=name)
        if 'writes no traces' in writer[1]:                       # (Axiom A21: an implementation need not write traces; it reads those of Rustimo)
            f = os.path.join(tmp.name, d + name)
            with open(f, 'w', encoding='utf-8') as h: h.write(text)
            run_file(f, '--trace', d, command=[os.path.join(ROOT, 'build', 'rustimo')])
        elif writer != want: return f'{name}: the traced run differs: {writer}, not {want}'
        if not os.path.exists(d): return None if want[2] else f'{name}: no trace'
        with open(d, encoding='utf-8') as h: states = re.split(r'(?m)^(?=@state )', h.read())[1:]
        pick = states if len(states) < 6 else states[:2] + states[2:-1:max(1, len(states) // 3)] + states[-1:]
        for s in pick:
            r = run(s, name='s.imo')
            if (r[0], r[2]) != (want[0], want[2]): return f'{name}, {s.splitlines()[0]}: {r}, not {want}'
        return None
    T = [(f, open(os.path.join(SPEC, 'programs', f), encoding='utf-8').read()) for f in progs] + [(f'p{i}.hum.imo', t) for i, t in enumerate(extra)]
    if SLOW: T = T[::3]
    report('traces', len(T), [r for r in pool(one, T) if r])


def translated(source, to):
    """the translation of a human program, run"""
    d = os.path.join(tmp.name, str(next(count))); os.makedirs(d); f = os.path.join(d, 't.hum.imo')
    with open(f, 'w', encoding='utf-8') as h: h.write(source)
    p = subprocess.run(cli() + ['translate', f, '--to', to], capture_output=True, timeout=TIMEOUT, preexec_fn=limits)
    if p.returncode: return '', f'translate: {p.stderr.decode()}', p.returncode
    text, _, table = p.stdout.decode('utf-8').partition('⍝ program-local symbols') if to == 'bin' else (p.stdout.decode('utf-8'), '', '')
    g = os.path.join(d, 'u.imo' if to == 'spec' else 'u.bin.imo')
    with open(g, 'w', encoding='utf-8') as h: h.write(text)
    if table:
        with open(os.path.join(d, 'u.sbl'), 'w', encoding='utf-8') as h: h.write('⍝' + table)
    return run_file(g, '--out', 'hum')


def notations():
    T = []
    for f in sorted(os.listdir(SPEC)):
        if not f.endswith('.txt') or f == 'runs.txt' or (ONLY and f[:-4] not in ONLY): continue
        with open(os.path.join(SPEC, f), encoding='utf-8') as h: ls = [fields(l.rstrip('\n')) for l in h if l.strip() and not l.startswith('# ')]
        T += [(p, defs) for p, defs in ls if not p[3] and not p[2].startswith('!')]      # programs without options that print a value
    if '--all' not in sys.argv: T = T[::{'pymo': 12, 'compimo': 6}.get(CORE, 2)]
    def one(t):
        p, defs = t; source = f'{defs}main in {p[0]} := {p[1]}\n'; want = run(source, '--out', 'hum')
        if want[2]: return None                                   # (a text, or a value that has no normal form)
        for to in ('spec', 'bin'):
            got = translated(source, to)
            if got != want: return f'{p[0]} := {p[1]}  {p[4]}\n   {to}  {got}\n   want {want}'
        if ' in S' in p[4] or not re.match(r'(Prop|Verdict|List\(Prop\)|Cls|Set)', p[0]): return None
        out, err, rc = run(source, '--out', 'spec')
        if '∣' in out or '…' in want[0]: return None              # the set of σ(x, S) and a guard that is no statement are written in the program only
        head = re.search(r'(?m)^main ∶ (.*)$', spec_text(source))[1].replace('Clsᶜ', 'Cls')
        got = run(f'{defs}@spec\nmain ∶ {head}\nmain ≔ {out}', '--out', 'hum') if not rc else ('', err, rc)
        return None if got == want else f'{p[0]} := {p[1]}  {p[4]}\n   its spec output {out}\n   got  {got}\n   want {want}'
    report('programs in the three notations', len(T), [r for r in pool(one, T) if r])


def spec_text(source):
    f = os.path.join(tmp.name, f'{next(count)}.hum.imo')
    with open(f, 'w', encoding='utf-8') as h: h.write(source)
    return subprocess.run(cli() + ['translate', f, '--to', 'spec'], capture_output=True, timeout=TIMEOUT, preexec_fn=limits).stdout.decode('utf-8')


def names():
    with open(os.path.join(ROOT, 'docs', 'doc1.sbl'), encoding='utf-8') as h: rows = [l for l in h.read().split('\n') if l.strip() and not l.startswith(('⍝', '#', '--'))]
    with open(os.path.join(SPEC, 'release.json'), encoding='utf-8') as h: old = json.load(h)
    got = hashlib.sha256('\n'.join(rows[:old['rows']]).encode()).hexdigest()
    rep(f"the {old['rows']} symbol codes of release {old['release']} are unchanged", got == old['sha256'])
    with open(os.path.join(ROOT, 'lib', 'prelude.bin.imo'), 'rb') as h: got = hashlib.sha256(h.read()).hexdigest()
    with open(os.path.join(ROOT, 'lib', 'prelude.sha256'), encoding='utf-8') as h: rep('the all-binary prelude has the recorded content hash', h.read().split()[0] == got)


def guide():
    """the programs of docs/foundation.md: ```imo OPTIONS … ``` is a program, the ```text block after it is what it prints; [n]: the exit status"""
    with open(os.path.join(ROOT, 'docs', 'foundation.md'), encoding='utf-8') as h:
        T = re.findall(r'(?ms)^```imo *([^\n]*)\n(.*?)^```\n```text\n(.*?)^```$', h.read())
    def one(t):
        options, text, want = t; m = re.search(r'\n\[(\d)\]\n$', want); status = int(m[1]) if m else 0
        out, err, got = run(text, *options.split()); lines = '\n'.join(l.strip('\n') for l in (out, err) if l.strip())
        return None if (lines, got) == ((want[:m.start()] if m else want.rstrip('\n')), status) else f'{text.splitlines()[-1]}: {lines!r} [{got}]'
    report('guide', len(T), [r for r in pool(one, T) if r])


ALL = dict(names=names, runs=runs, cases=cases, codes=codes, classes=classes, records=records, hf=hf, tower=tower, factors=factors, orders=orders, core=core, erasure=erasure, notations=notations, traces=traces, guide=guide)
if CORE == 'compimo': subprocess.run(cli() + ['prelude'], check=True, stdout=subprocess.DEVNULL)      # the library is compiled once, without the limits of the tests
for p in PARTS or (['cases'] if ONLY else ALL):
    if p not in ALL: sys.exit(f'no part {p!r}: ' + ', '.join(ALL))
    ALL[p]()
sys.exit(0 if rep.done() else 1)
