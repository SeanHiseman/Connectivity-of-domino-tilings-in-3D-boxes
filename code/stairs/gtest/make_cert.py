"""Turn a design (design.py output) into a certificate with two sides.

Writes cert_t{t}.json containing t, a, b, d, dims, C, the exterior W (dominoes
of the found box tiling outside R), and two tilings of R: one whose exit is on
the left strip and one whose exit is on the right strip.
"""
import sys
import json
from itertools import product
sys.path.insert(0, '.')
from design import nbrs, lvl, matcher

d = json.load(open(sys.argv[1]))
t, a, b = d['t'], d['a'], d['b']
C = {tuple(x) for x in d['C']}
box = set(product(*map(range, d['dims'])))
R = {x for x in box if lvl(x) < t} | C
T = {}
for x, y in d['tiling']:
    T[tuple(x)] = tuple(y)
    T[tuple(y)] = tuple(x)
W = sorted([list(x), list(y)] for x, y in T.items() if x < y and x not in R and y not in R)
assert all((x in R) == (T[x] in R) for x in box)


def tiling_with(exit_domino):
    cells = R - set(exit_domino)
    adj = {x: [y for y in nbrs(x) if y in cells] for x in cells}
    m = matcher(cells, adj)
    if m is None:
        return None
    m[exit_domino[0]], m[exit_domino[1]] = exit_domino[1], exit_domino[0]
    return sorted([list(x), list(y)] for x, y in m.items() if x < y)


sides = {}
for name, cands in [('left', [((i, t-2-i, 2), (i, t-2-i, 1)) for i in range(a)]),
                    ('right', [((t-2-j, j, 2), (t-2-j, j, 1)) for j in range(b)])]:
    for e in cands:
        til = tiling_with(e)
        if til:
            sides[name] = til
            print(name, 'exit', e)
            break
assert set(sides) == {'left', 'right'}, 'one side has no tiling'
out = {k: d[k] for k in ('t', 'a', 'b', 'd', 'dims', 'C')}
out['W'] = W
out.update(sides)
name = f'cert_t{t}.json'
json.dump(out, open(name, 'w'), separators=(',', ':'))
print('saved', name, 'exterior dominoes', len(W))
