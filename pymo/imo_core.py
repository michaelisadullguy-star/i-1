"""
imo.py -- reader + lazy evaluator for  i-1  (source files: *.imo).

Axiomic alphabet:   1 0 . <space> ( ) <newline>
Numerals:   a maximal run of 0/1 with at most one radix point is a number of Q[i], written in base i-1.
            `101`    is the Gaussian integer  1 + (i-1)^2  as the fraction  101 / 1
            `0.1`    is  1 / (i-1)          (digits after the point divide by (i-1)^k)
            The foundation is the Gaussian integers: a Gaussian integer is a lazy list of digits, least significant first.
            A Gaussian rational is built from them, a pair (numerator, denominator); the reader holds every numeral as such a
            pair (a Gaussian integer with denominator 1), so one set of operations serves integers and fractions.
Terms:      numeral | name | ( t t ... )  application | ( x y ... ↦ t )  abstraction
Programs:   one definition per logical line:   name x y ... ≔ term      (names may be recursive)
Everything that is not 1 0 . space ( ) newline is a name (non-axiomic).
Evaluation is lazy (call-by-need), so infinite objects (streams, function spaces) are ordinary values.
"""
import sys, threading
from base_b import val as b_value

# ------------------------------------------------------------ lexer
def lex(text):
    toks, i, n, depth = [], 0, len(text), 0
    while i < n:
        c = text[i]
        if c in ' \t\r': i += 1
        elif c == '\n':
            if depth == 0: toks.append(('NL',))
            i += 1
        elif c in '()':
            depth += 1 if c == '(' else -1
            toks.append((c,)); i += 1
        elif c in '01.':
            j = i
            while j < n and text[j] in '01.': j += 1
            s = text[i:j]
            assert s.count('.') <= 1, s
            toks.append(('NUM', s)); i = j
        else:
            j = i
            while j < n and text[j] not in ' \t\r\n()01.': j += 1
            toks.append(('NAME', text[i:j])); i = j
    return toks

# ------------------------------------------------------------ parser -> de Bruijn AST
# ('V',k) ('L',b) ('A',f,x) ('G',name)
def num_ast(s):
    def int_ast(bits):
        r = ('G', '⊥')
        for ch in bits:                      # MSB first -> build LSB-first list from the top down
            r = ('A', ('A', ('G', '∷'), ('G', '⊤' if ch == '1' else '⊥')), r)
        return r
    if '.' not in s:
        return ('A', ('A', ('G', '⊗'), int_ast(s)), int_ast('1'))
    a, b = s.split('.')
    bits = a + b
    assert bits, "empty numeral"
    den = '1' + '0' * len(b)
    return ('A', ('A', ('G', '⊗'), int_ast(bits)), int_ast(den))

def parse_seq(ts, i, end, scope):
    items = []
    while i < end:
        a, i = parse_item(ts, i, scope)
        items.append(a)
    assert items, "empty application"
    ast = items[0]
    for x in items[1:]:
        ast = ('A', ast, x)
    return ast

def match_paren(ts, i):
    depth = 0
    k = i
    while True:
        if ts[k][0] == '(': depth += 1
        elif ts[k][0] == ')':
            depth -= 1
            if depth == 0: return k
        k += 1

def parse_item(ts, i, scope):
    t = ts[i]
    if t[0] == 'NUM': return num_ast(t[1]), i + 1
    if t[0] == 'NAME':
        nm = t[1]
        if nm in scope:
            return ('V', scope[::-1].index(nm) + 1), i + 1
        return ('G', nm), i + 1
    assert t[0] == '(', t
    close = match_paren(ts, i)
    arrow, depth = None, 0
    for k in range(i + 1, close):
        if ts[k][0] == '(': depth += 1
        elif ts[k][0] == ')': depth -= 1
        elif depth == 0 and ts[k] == ('NAME', '↦'): arrow = k
    if arrow is not None:
        params = [ts[m][1] for m in range(i + 1, arrow)]
        ast = parse_seq(ts, arrow + 1, close, scope + params)
        for _ in params: ast = ('L', ast)
        return ast, close + 1
    return parse_seq(ts, i + 1, close, scope), close + 1

def parse_program(text):
    toks = lex(text)
    lines, cur = [], []
    for t in toks:
        if t[0] == 'NL':
            if cur: lines.append(cur); cur = []
        else: cur.append(t)
    if cur: lines.append(cur)
    defs = []
    for ln in lines:
        a = ln.index(('NAME', '≔'))
        head = [t[1] for t in ln[:a]]
        name, params = head[0], head[1:]
        ast = parse_seq(ln, a + 1, len(ln), params)
        for _ in params: ast = ('L', ast)
        defs.append((name, ast))
    return defs

# ------------------------------------------------------------ evaluator (call-by-need)
class Refused(RuntimeError):
    """a guard, a cast or an assertion refused a value (the result err of docs/spec Definition 7.2): the exact reason"""
class Undefined(RuntimeError):
    """the undefined value (⊥ of Definition 7.2): no value, no failure"""
    def __init__(s): super().__init__("undefined: a mapping was applied outside its domain")
class Halted(RuntimeError):
    """the run was stopped by a resource bound (Definition 10.10)"""

UNSURE = [0]                    # how many values with the certified bit U have been demanded: what is evaluated in between has the bit U

class Th:
    __slots__ = ('f', 'v')
    def __init__(s, f): s.f = f
    def force(s):
        f = s.f
        if f is not None:
            u = UNSURE[0]; s.v = v = f()
            s.f = None if UNSURE[0] == u else _uncertified(v)
        return s.v

def _uncertified(v):
    """what an evaluated thunk with the bit U does when it is demanded again"""
    def f(): UNSURE[0] += 1; return v
    return f

def apart(f):
    """evaluate with a certified bit of its own: (the value, is its bit U?); the bit of the evaluation around it is not touched"""
    u = UNSURE[0]
    try: v = f(); return v, UNSURE[0] != u
    finally: UNSURE[0] = u
class Val:
    """an argument that is already a value (a lambda, a global function): forcing it is free"""
    __slots__ = ('v',)
    def __init__(s, v): s.v = v
    def force(s): return s.v
def done(v): return Val(v)

# the strict operations of two numbers (docs/spec Definition 7.2)
STRICT = {'⊞', '⊟', '⊠', '÷', '^', '≐', '≠', '≺', '⩽', '≻', '⩾', 'gcd', 'max', 'min'}
BOTH = 'bothᴷ'

def dominated(f):
    """a strict operation of two numbers that evaluates both of them first:  λx y. bothᴷ f x y  for the definition f.  An evaluation stops at the
    first undefined value that it demands; when that is the outcome of a run, the run is made again with such operations, which find a failure of
    another demanded argument, if there is one (err dominates ⊥)"""
    return ('L', ('L', ('A', ('A', ('A', ('G', BOTH), f), ('V', 2)), ('V', 1))))

class Machine:
    """compiles the de Bruijn terms of all definitions to Python closures (call-by-need, same semantics as a graph reducer):
       * a bound variable is a Python local holding a thunk; a global is a shared thunk;
       * an argument is passed as a thunk, except variables, globals and lambdas, which need none;
       * every closed sub-term (numerals, string literals, ...) is evaluated at most once for the whole run (it is floated out);
       * sub-terms nested too deeply for one Python expression are lifted into helper functions of their free variables;
       * a definition is compiled when it is first needed, with everything that it refers to.
    defs: (name, a term or a function that makes it);  one: the names whose application is a single step of a run (the primitive operations
    of the calculus, docs/spec §10.1);  steps: the step bound of the run, or None;  dominate: see dominated"""
    DEEP = 40

    def __init__(self, defs, one=frozenset(), steps=None, dominate=False):
        self._fv, self._key, self._intern = {}, {}, {}
        self.G, self.source = {}, dict(defs)
        assert len(self.source) == len(defs), "a name is defined twice"
        self.one, self.dominate = one, dominate
        self.ns = {'Th': Th, 'done': Val}
        if steps is not None: self.bound(steps)
        self.counts = steps is not None
        self.fun = set()                 # globals whose value is a lambda: bound directly
        self.gname = {}
        self.consts = {}                 # closed term -> name of its shared thunk
        self.out = []                    # generated helper definitions
        self.n = 0
        self.arity = {}                  # a global function of n parameters is also a Python function of n arguments
        self.primitives()

    def bound(self, steps):
        left = [steps]
        def step():
            left[0] -= 1
            if left[0] < 0: raise Halted("the step bound was reached; the run has no result")
        self.ns['step'] = step

    def compile(self, names):
        """compile the definitions of these names, and of all that they refer to"""
        todo, new = [n for n in names if n not in self.G], {}
        while todo:
            name = todo.pop()
            if name in self.G or name in new: continue
            t = self.source.get(name)
            assert t is not None, f"undefined symbol {name}"
            if callable(t): t = t()
            if self.dominate and name in STRICT: t = dominated(t)
            new[name] = t; stack = [t]
            while stack:
                a = stack.pop()
                if a[0] == 'G': todo.append(a[1])
                elif a[0] == 'L': stack.append(a[1])
                elif a[0] == 'A': stack += (a[1], a[2])
        for name, t in new.items():
            self.G[name] = Th(None); self.G[name].f = _unset(name)
            if t[0] == 'L':
                n, b = 0, t
                while b[0] == 'L': n += 1; b = b[1]
                self.arity[name] = n; self.fun.add(name)
        self.install(new)

    def install(self, new):
        """generate and run the Python code of definitions whose names have their thunks already"""
        bodies = []
        for name, t in new.items():
            self.counting = self.counts and name not in self.one
            for _ in range(self.arity.get(name, 0)): t = t[1]
            bodies.append((name, self.value(t, self.arity.get(name, 0))[0]))
        src = '\n'.join(self.out) + '\n'
        self.out = []
        for name, e in bodies:
            if name in self.fun:
                n = self.arity[name]
                ps = ', '.join(f'v{k}' for k in range(n))
                src += f'def {self.Fname(name)}({ps}):\n' + ('    step()\n' if self.counts and name not in self.one else '') + f'    return {e}\n'
                src += f'{self.fname(name)} = {self.curried(self.Fname(name), n)}\n'
        src += 'def _install(G):\n    pass\n'
        for name, e in bodies:
            if name not in self.fun: src += f'    G[{name!r}].f = (lambda: {e})\n'
        exec(compile(src, '<imo>', 'exec'), self.ns)
        for name, _ in bodies:
            if name in self.fun: self.G[name].f = None; self.G[name].v = self.ns[self.fname(name)]
        self.ns['_install'](self.G)

    @staticmethod
    def curried(f, n):
        cur = f"{f}({', '.join(f'v{k}' for k in range(n))})"
        for k in reversed(range(n)): cur = f'(lambda v{k}: {cur})'
        return cur

    def override(self, name, n, f):
        """a primitive of the machine: the global function `name` of n parameters is the Python function f (of thunks)"""
        self.G[name] = Th(None); self.arity[name] = n; self.fun.add(name)
        self.ns[self.Fname(name)] = f
        self.ns[self.fname(name)] = eval(self.curried(self.Fname(name), n), self.ns)
        self.G[name].v = self.ns[self.fname(name)]

    def primitives(self):
        """the primitives of the results (lib/verdict.imo; docs/spec Definitions 7.2 and 7.4, rules (forget), (err) and (undef))"""
        def fail(a): raise Refused(apart(lambda: text_of(self, a.force()))[0])
        def unsure(a): UNSURE[0] += 1; return a.force()
        def reset(a): return list_value(self, apart(lambda: to_list(a.force()))[0])
        def certain(a):
            try: ds, u = apart(lambda: to_list(a.force()))
            except Undefined: raise Refused("! refuses an undefined value: a mapping was applied outside its domain") from None
            if u: raise Refused("! refuses an uncertified value: a guard it passed is undetermined at its budget")
            return list_value(self, ds)
        def both(f, x, y):
            undefined = False
            for a in (x, y):
                try: apart(lambda: [to_list(z) for z in to_pair(self.val('⊜')(a))])
                except Undefined: undefined = True
            if undefined: raise Undefined()
            return f.force()(x)(y)
        def undefined(): raise Undefined()
        for name, n, f in (('errᴷ', 1, fail), ('unsureᴷ', 1, unsure), ('resetᴷ', 1, reset), ('assertᴷ', 1, certain), (BOTH, 3, both)): self.override(name, n, f)
        self.G['undefᴷ'] = Th(undefined)

    def term(self, t):
        """the thunk of a closed term over the globals"""
        name = f'<{len(self.G)}>'
        self.source[name] = t; self.compile([name])
        return self.G[name]

    # -- names
    def g(self, name):
        if name not in self.gname:
            k = f'g{len(self.gname)}'; self.gname[name] = k; self.ns[k] = self.G[name]
        return self.gname[name]
    def fname(self, name):
        self.g(name); return 'f' + self.gname[name][1:]
    def Fname(self, name):
        self.g(name); return 'F' + self.gname[name][1:]
    def fresh(self, p):
        self.n += 1; return f'{p}{self.n}'

    @staticmethod
    def free(t, d, acc, d0=None):
        """levels (0-based, from the root) of the variables free in t — bound outside t — for t at binder depth d"""
        if d0 is None: d0 = d
        if t[0] == 'V':
            if t[1] <= d and d - t[1] < d0: acc.add(d - t[1])
        elif t[0] == 'L': Machine.free(t[1], d + 1, acc, d0)
        elif t[0] == 'A': Machine.free(t[1], d, acc, d0); Machine.free(t[2], d, acc, d0)
        return acc

    def fv(self, t):
        """the greatest (index - number of binders inside t above the variable) over the variables of t, memoised per node: t is closed iff it is <= 0
        (a term is a tree of tuples, and a long list is a deep spine: asking each sub-term again would take quadratic time)"""
        m = self._fv.get(id(t))
        if m is None:
            tag = t[0]
            if tag == 'V': r = t[1]
            elif tag == 'G': r = 0
            elif tag == 'L': r = self.fv(t[1]) - 1
            else: r = max(self.fv(t[1]), self.fv(t[2]))
            m = self._fv[id(t)] = (r, t)                 # t is kept, so that its id stays its own
        return m[0]

    def closed(self, t, d):
        return self.fv(t) <= 0

    def key(self, t):
        """a small integer for the structure of t (equal terms get the same one), memoised per node"""
        m = self._key.get(id(t))
        if m is None:
            tag = t[0]
            if tag == 'A': s = ('A', self.key(t[1]), self.key(t[2]))
            elif tag == 'L': s = ('L', self.key(t[1]))
            else: s = tuple(t)
            r = self._intern.setdefault(s, len(self._intern))
            m = self._key[id(t)] = (r, t)
        return m[0]

    def const(self, t):
        key = (self.key(t), self.counting) if self.counts else self.key(t)
        if key not in self.consts:
            e, _ = self.value(t, 0)
            k = self.fresh('c'); self.consts[key] = k
            self.ns[k] = Th(None)
            self.out.append(f'{k}.f = (lambda: {e})')
        return self.consts[key]

    def lift(self, t, d, e):
        """turn an expression that is nested too deeply into a call of a helper function of its free variables"""
        fv = sorted(Machine.free(t, d, set()))
        args = ', '.join(f'v{l}' for l in fv)
        h = self.fresh('h')
        self.out.append(f'def {h}({args}):\n    return {e}')
        return f'{h}({args})', 1

    # -- code generation:  value(t, d) -> python expression for the value (WHNF) of t;  thunk(t, d) -> expression for a thunk of t
    def value(self, t, d):
        tag = t[0]
        if tag == 'G': return (self.fname(t[1]) if t[1] in self.fun else f'{self.g(t[1])}.force()'), 1
        if tag == 'V': return f'v{d - t[1]}.force()', 1
        if tag == 'L':
            b, nb = self.value(t[1], d + 1)
            if self.counts and self.counting and t[1][0] != 'L': b, nb = f'(step() or {b})', nb + 1
            e, n = f'(lambda v{d}: {b})', nb + 1
        else:
            if d > 0 and self.closed(t, d):
                return f'{self.const(t)}.force()', 1
            spine = []
            while t[0] == 'A': spine.append(t[2]); t = t[1]
            spine.reverse()
            if t[0] == 'G' and t[1] in self.arity and len(spine) >= self.arity[t[1]]:
                k = self.arity[t[1]]                    # a saturated call of a global function: one Python call
                xs = [self.thunk(a, d) for a in spine[:k]]
                n = max([x[1] for x in xs] + [0]) + 1
                parts = [f"{self.Fname(t[1])}({', '.join(x[0] for x in xs)})"]
                spine = spine[k:]
            else:
                f, n = self.value(t, d)
                parts = [f]
            for a in spine:
                x, na = self.thunk(a, d)
                parts.append(f'({x})'); n = max(n, na + 1)
            e = ''.join(parts); n += 1
            t = None
        if n > self.DEEP and t is not None:
            return self.lift(t, d, e)
        return e, n

    def thunk(self, t, d):
        tag = t[0]
        if tag == 'G': return self.g(t[1]), 0
        if tag == 'V': return f'v{d - t[1]}', 0
        if tag == 'A' and self.closed(t, d): return self.const(t), 0
        e, n = self.value(t, d)
        if n > self.DEEP:
            e, n = self.lift(t, d, e)
        if tag == 'L': return f'done({e})', n + 1
        return f'Th(lambda: {e})', n + 1

    def val(self, name):
        if name not in self.G: self.compile([name])
        return self.G[name].force()

def _unset(name):
    def f(): raise RuntimeError(f"{name} has no compiled body")
    return f

# ------------------------------------------------------------ decoding
TT, FF = done('T'), done('F')
def to_bool(v): return v(TT)(FF) == 'T'
def cell(v, what):
    """the cell of a list, ('C', head, tail) or ('N',); a value that is none (a number, a function) is an error"""
    try: r = v(CONS_TH)(NIL_TH)
    except TypeError: r = None
    if type(r) is not tuple or r[0] not in ('C', 'N'): raise Refused(f"{what} was expected")
    return r
CONS_TH = done(lambda h: lambda t: ('C', h, t))
NIL_TH = done(('N',))
def to_list(v):
    out = []
    r = cell(v, 'a list')
    while r[0] == 'C':
        out.append(1 if to_bool(r[1].force()) else 0)
        r = cell(r[2].force(), 'a list')
    return out
PAIR_TH = done(lambda a: lambda b: (a, b))
def to_pair(v):
    try: r = v(PAIR_TH)
    except TypeError: r = None
    if type(r) is not tuple or len(r) != 2: raise Refused("a pair was expected")
    return r[0].force(), r[1].force()
def stream_nth(v, n):
    for _ in range(n + 1):
        r = cell(v, 'a stream')
        if r[0] != 'C': raise Refused("a stream was expected")
        v = r[2].force() if n else None; n -= 1
    return r[1].force()

def char_code(M, v):
    """the code point of a 𝕮 value (a natural number, as a ℚ[i] pair whose canonical form is (n, 1)), None when it is none"""
    z, m = to_pair(v)
    if to_list(m) != [1]: z, m = to_pair(M.val('⊜')(done(v)))       # ((n, 1) is its own canonical form)
    re, im = b_value(to_list(z))
    return re if im == 0 and 0 <= re <= 0x110000 and to_list(m) == [1] else None

def text_of(M, v):
    """a 𝕊 value -> python str"""
    out, r = [], cell(v, 'a text')
    while r[0] == 'C':
        k = char_code(M, r[1].force())
        out.append('\ufffd' if k is None or k > 0x10FFFF or 0xD800 <= k <= 0xDFFF else chr(k)); r = cell(r[2].force(), 'a text')
    return ''.join(out)

def list_value(M, digs):
    """python digit list (LSB first) -> language value"""
    TV = M.val('⊤'); FV = M.val('⊥'); CONS = M.val('∷')
    v = FV
    for d in reversed(digs):
        v = CONS(done(TV if d else FV))(done(v))
    return v

def load(*paths):
    """parse and link one or more .imo files into a Machine"""
    defs = []
    for p in paths:
        defs += parse_program(open(p, encoding='utf-8').read())
    M = Machine(defs)
    M.compile([n for n, _ in defs])
    return M

def run_big(fn):
    sys.setrecursionlimit(10**7)
    threading.stack_size(1 << 29)
    res = {}
    def w():
        try: res['v'] = fn()
        except BaseException as e:
            import traceback; traceback.print_exc(); res['e'] = e
    th = threading.Thread(target=w); th.start(); th.join()
    return res.get('v')
