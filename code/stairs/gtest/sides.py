import sys, json
from itertools import product
sys.path.insert(0, '.')
from design import nbrs, lvl, matcher

d = json.load(open(sys.argv[1]))
t, a, b = d['t'], d['a'], d['b']
C = {tuple(x) for x in d['C']}
box = set(product(*map(range, d['dims'])))
T = {tuple(x): tuple(y) for x, y in d['tiling']}
T.update({v: k for k, v in list(T.items())})
R = {x for x in box if lvl(x) < t} | C
def tiles_with(forced):
    cells = R - {c for e in forced for c in e}
    adj = {x: [y for y in nbrs(x) if y in cells] for x in cells}
    return matcher(cells, adj)
exit_now = [(x, T[x]) for x in C if x[2] == 2 and lvl(T[x]) == t-1 and T[x][2] == 1]
print('exit in found tiling:', exit_now)
left = [((i, t-2-i, 2), (i, t-2-i, 1)) for i in range(a)]
right = [((t-2-j, j, 2), (t-2-j, j, 1)) for j in range(b)]
for name, opts in [('left', left), ('right', right)]:
    for e in opts:
        m = tiles_with([e])
        print(name, e, 'R minus this exit domino tiles:', m is not None)
