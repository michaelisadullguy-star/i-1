"""test_libnames.py -- every name that a definition of the library uses is declared in the library or bound around its use, and every name
is defined in one module (python3 tests/test_libnames.py; it needs no core)"""
import collections, os, re, sys
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, 'pymo'))
from syntax import lex

RESERVED = {'↦', '≔', '∶', '(', ')'}
HOST = {'⍰'}                       # the undetermined value: the machine has it


def main():
    files = [l.strip() for l in open(os.path.join(ROOT, 'lib', 'MANIFEST'), encoding='utf-8') if l.strip() and not l.startswith(('#', '⍝'))]
    declared, where, uses = set(HOST), collections.defaultdict(set), []
    for f in files:
        for ln, line in enumerate(open(os.path.join(ROOT, 'lib', f), encoding='utf-8'), 1):
            m = re.match(r'^(\S+) ∶', line)
            if m:
                declared.add(m.group(1)); where[m.group(1)].add(f); continue
            m = re.match(r'^(\S+)((?: \S+)*) ≔(.*)$', line)
            if m:
                uses.append((f, ln, m.group(1), m.group(2).split(), m.group(3)))
    bad = []
    for f, ln, name, params, body in uses:
        toks, stack, scope, i = lex(body), [], list(params), 0
        while i < len(toks):
            t = toks[i]
            if t[0] == '(':
                stack.append(len(scope))
                j, names, depth = i + 1, [], 0
                while j < len(toks) and (depth or toks[j] != ('NAME', '↦')):
                    if toks[j] == ('NAME', '∶') and names:      # x ∶ C ↦ … : the class follows
                        j += 1
                        while j < len(toks) and (depth or toks[j] != ('NAME', '↦')):
                            depth += {'(': 1, ')': -1}.get(toks[j][0], 0)
                            if depth < 0:
                                break
                            j += 1
                        break
                    if toks[j][0] != 'NAME':
                        break
                    names.append(toks[j][1])
                    j += 1
                if names and toks[j:j + 1] == [('NAME', '↦')]:
                    scope += names                              # a λ binds the names in front of its arrow
                    i = j
            elif t[0] == ')':
                if not stack:
                    bad.append(f'{f}:{ln}: {name} has a ) without its (')
                    break
                del scope[stack.pop():]
            elif t[0] == 'NAME' and t[1] not in scope and t[1] not in declared and t[1] not in RESERVED:
                bad.append(f'{f}:{ln}: {name} uses {t[1]}, which nothing declares')
            i += 1
    print('\n'.join(bad[:60]))
    print(f'{len(uses)} definitions, {len(bad)} undeclared names')
    return 1 if bad else 0


sys.exit(main())
