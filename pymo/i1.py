"""
i1.py -- command line of Pymo, the Python interpreter of i-1 (Rustimo, the Rust one, and Cimo, the C one, have the same commands and print the same bytes).

  python3 pymo/i1.py run       FILE... [SETTING...]    run the program: evaluate `main` and print it (also:  i1.py FILE...)
  python3 pymo/i1.py check     FILE...                 load the prelude and FILE(s), run the class checker
  python3 pymo/i1.py translate FILE... --to spec|bin   re-spell the checked program (prelude excluded); `bin` also prints the local symbol table
  python3 pymo/i1.py eval      FILE... NAME [N]        evaluate NAME and print it by its declared class (ℚ[i] value, stream element N, tree, string, Bool)
  python3 pymo/i1.py text      FILE... NAME            evaluate NAME as a String and print it

Settings of a run (they never change its result):
  --out bin|spec|hum|text   how the result is written: its code, a term in the spec or the human notation, or the text itself.  Without it:
                            an `@out …` line in the program, else text for a String or a Char, else the notation main is written in
  --n N                     the element of a stream, or the approximation of a real number, that is printed (default 10)
  --verdict                 say on standard error whether the result is certified:  certified: T, certified: U or certified: undefined
  --strict                  status 1 for a result that is uncertified or undefined
  --steps N, --timeout S    stop the run after N reduction steps, after S seconds
Exit status: 0 a result, 1 a failure (the reason is on standard error), 2 a usage error, 4 the run was halted by a bound.

FILE notation follows the extension:  x.imo / x.spec.imo = spec,  x.hum.imo = human,  x.bin.imo = binary (prelude.bin.imo is trusted).
"""
import math, os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import imo, output, settings
from imo import load, to_pair, to_list, stream_nth, run_big, Refused, Undefined
from classes import ClassError, DemandError, PlaceholderError
from syntax import show_type
from base_b import val
from fractions import Fraction

def load_files(files, steps=None, dominate=False):
    prelude = [f for f in files if f.endswith('prelude.bin.imo')]
    p = load(files, trusted=prelude, prelude=not prelude, collect=True, steps=steps, dominate=dominate)
    if not p.errors:
        if steps is not None: p.machine.bound(math.inf)          # the registration of a system is not a part of the run
        p.register()
        if steps is not None: p.machine.bound(steps)
    return p

def report(p):
    for f, w, m in p.errors:
        w = re.sub('^[𝔎ℭ]‹(.*)›$', r'class \1', str(w))              # the record of a class is the declaration of the class
        print(f"error in {os.path.basename(f)}: " + (m if m.startswith(w) or m.endswith(' is defined twice') else f"{w}: {m}"))
    return 1

def run(rest):
    try: s, files = settings.parse_settings(rest)
    except settings.UsageError as e: print(e, file=sys.stderr); return 2
    p = load_files(files, s.steps)
    if p.errors: return report(p)
    settings.start_clock(s.timeout)
    def go():
        try: output.run_main(p, s.out, s.n)
        except Undefined:                                      # err dominates ⊥: is another argument of a strict operation a failure?
            try: output.run_main(load_files(files, s.steps, dominate=True), s.out, s.n, write=lambda t: None)
            except Refused: raise
            except Exception: pass
            raise
    return settings.finish(s, go)

def qval(v):
    p, d = to_pair(v)
    a, b = val(to_list(p)), val(to_list(d))
    n = b[0] ** 2 + b[1] ** 2
    return Fraction(a[0] * b[0] + a[1] * b[1], n), Fraction(a[1] * b[0] - a[0] * b[1], n)

def qfmt(v):
    re, im = qval(v)
    s = f"{re}" if im == 0 else f"{re} + {im} i"
    return f"{s}   (≈ {float(re):.12g}" + ("" if im == 0 else f" + {float(im):.12g} i") + ")"

def sfmt(v):
    from imo_core import cell
    out, r = [], cell(v, 'a text')
    while r[0] == 'C':
        out.append(chr(int(qval(r[1].force())[0]))); r = cell(r[2].force(), 'a text')
    return ''.join(out)

def tfmt(P, v, n=None):
    """a Cayley–Dickson tree; if its leaves are streams, show element n of each"""
    M = P.machine
    if imo.to_bool(M.val('◀')(imo.done(v))):
        a, b = to_pair(M.val('▶')(imo.done(v)))
        return '⟨' + tfmt(P, a, n) + ', ' + tfmt(P, b, n) + '⟩'
    leaf = M.val('▶')(imo.done(v))
    if n is not None: leaf = stream_nth(leaf, n)
    re, im = qval(leaf)
    return f"{float(re):.10g}" + ("" if im == 0 else f" + {float(im):.10g} i") if n is not None else (f"{re}" if im == 0 else f"({re} + {im} i)")

def show(P, name, n):
    """evaluate NAME and print it according to its declared class"""
    cls = P.checker.norm(P.checker.sigs[name][0])
    v = P.val(name)
    head = cls[1] if cls[0] == 'K' else ''
    if head == '𝔖' or (cls[0] == 'K' and cls[1] == 'ℝ'):
        if n is None: n = 10
        return f"element {n} of the stream:  " + qfmt(stream_nth(v, n))
    if head == '𝔏' and cls[2][0][1] == '𝕮':
        return sfmt(v)
    if head == '𝔗':
        inner = cls[2][0]
        streams = inner[0] == 'K' and inner[1] == '𝔖'
        return (f"element {n if n is not None else 10} of each leaf:  " if streams else '') + tfmt(P, v, (n if n is not None else 10) if streams else None)
    if head == '𝔹': return 'true' if imo.to_bool(v) else 'false'
    if 'Ω' in show_type(cls): return output.Printer(P, 'hum').show(v, cls)     # statements (Prop): in the human notation
    return qfmt(v)

def demanded(e):
    """a definition by `unknown` was demanded: the message  x unknown  goes to the standard error (it is not part of the result), status 1"""
    sys.stdout.flush(); print(e, file=sys.stderr); return 1

def main():
    """the command line; a text that cannot be read, or a class error that is raised, is its message on the standard error, status 1"""
    try: return command()
    except (SyntaxError, AssertionError, ClassError, ValueError, LookupError) as e:
        sys.stdout.flush(); print(e.args[0] if isinstance(e, KeyError) else e, file=sys.stderr); return 1

def command():
    args = sys.argv[1:]
    if not args or args[0] in ('-h', '--help'): print(__doc__); return 0
    cmd, rest = args[0], args[1:]
    if cmd not in ('run', 'check', 'eval', 'text', 'translate') and os.path.exists(cmd):
        cmd, rest = 'run', args
    if cmd == 'run': return run(rest)
    if cmd == 'translate':
        to = rest[rest.index('--to') + 1]; files = [x for x in rest if x != '--to' and x != to]
        p = load_files(files)
        if p.errors: return report(p)
        print(p.spec_text() if to == 'spec' else p.bin_text(), end='')
        if to == 'bin' and p.doc1.local: print('\n' + p.local_table(), end='')
        return 0
    if cmd in ('check', 'eval', 'text'):
        n = None
        if cmd == 'check': files, name = rest, None
        else:
            files = [x for x in rest if os.path.exists(x)]; tail = [x for x in rest if not os.path.exists(x)]
            name = tail[0]; n = int(tail[1]) if len(tail) > 1 else None
        p = load_files(files)
        if name and not p.errors: name = p.hum.spec_name(name)
        if p.errors: return report(p)
        if cmd == 'check': print(f"ok: {len(p.user_statements())} statements checked"); return 0
        try:
            v = p.val(name)
            if cmd == 'text': print(sfmt(v)); return 0
            print(show(p, name, n)); return 0
        except (PlaceholderError, Refused) as e: return demanded(e)
        except (DemandError, output.PrintError) as e:
            print(f"error: {e}"); return 1
    print(__doc__); return 2

if __name__ == '__main__':
    rc = run_big(main)
    sys.exit(1 if rc is None else rc)        # an uncaught exception (printed as a traceback) is a failure: exit status 1, as in the other cores
