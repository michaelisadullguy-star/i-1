"""
settings.py -- the settings of a run (docs/spec §10.3, §16.6) and how a run ends.

A setting never changes the program, the class checking or the result: presentation (--out, --n, --verdict, --strict) and resource bounds
(--steps, --timeout).  Exit statuses: 0 a result, 1 a failure, 2 a usage error, 4 a halted run.
"""
import math, os, sys, threading
from imo_core import UNSURE, Refused, Undefined, Halted
from classes import DemandError, PlaceholderError
from output import MODES, PrintError

class UsageError(Exception): pass

class Settings:
    out = n = steps = timeout = None
    verdict = strict = False

def parse_settings(args):
    """(the settings, the remaining arguments); a UsageError has the message of a usage error"""
    s, rest, it = Settings(), [], iter(args)
    for a in it:
        def value(what, read=str):
            x = next(it, None)
            if x is None: raise UsageError(f"{a} takes {what}")
            try: return read(x)
            except ValueError: raise UsageError(f"{a} takes {what}") from None
        def natural(x):
            if not (x.strip().isascii() and x.strip().isdigit()): raise ValueError
            return int(x)
        def seconds(x):
            if not 0 <= float(x) < math.inf: raise ValueError
            return float(x)
        def mode(x):
            if x not in MODES: raise ValueError
            return x
        if a == '--verdict': s.verdict = True
        elif a == '--strict': s.strict = True
        elif a == '--out': s.out = value(f"one of {', '.join(MODES)}", mode)
        elif a == '--n': s.n = value("a natural number", natural)
        elif a == '--steps': s.steps = value("a natural number", natural)
        elif a == '--timeout': s.timeout = value("a number of seconds", seconds)
        elif a == '--trace':
            value("a file"); raise UsageError("--trace: this implementation writes no traces (it reads them: run FILE); Rustimo writes them")
        else: rest.append(a)
    return s, rest

def start_clock(seconds):
    """a time bound: the run is halted when it is still going on after that many seconds"""
    if seconds is None: return
    def stop():
        sys.stdout.flush()
        shown = int(seconds) if seconds == int(seconds) else seconds
        print(f"halted: the time bound of {shown} s was reached; the run has no result", file=sys.stderr, flush=True); os._exit(4)
    t = threading.Timer(seconds, stop); t.daemon = True; t.start()

def finish(s, run):
    """run the program and report how it ended: the messages on the standard error and the exit status"""
    def end(status, *lines):
        sys.stdout.flush()
        for ln in lines: print(ln, file=sys.stderr)
        return status
    def certified(t, sure):
        lines = [f"certified: {t}"] if s.verdict else []
        if not sure and s.strict: return end(1, *lines, "uncertified")
        return end(0, *lines)
    UNSURE[0] = 0
    try: run()
    except Undefined: return certified('undefined', False)
    except (PlaceholderError, Refused) as e: return end(1, e)
    except (PrintError, DemandError) as e: return end(1, f"error: {e}")
    except Halted as e: return end(4, f"halted: {e}")
    return certified('U', False) if UNSURE[0] else certified('T', True)
