# Counterexample to Conjecture 13. Run with python counterexample.py.
from collections import Counter
from classlocal import Model
from detour import parse
from pushprop import planar_dist
from random_test import straight
from steep_random import class_has_cut, mvals

# Floors 0, 1, 2 and planar target, top row first.
rows = """
><><s^s><s  ^^^^^v^^^^  vvvvvsvvvv  ><><s><><s
s><snsn^sn  ^^^^><sv^^  vvvvsn><vv  s><sns><sn
n^^nsns^ns  ^vv><snv^^  vs><n><svv  nssnsn><ns
><><nsn><n  ^><^sn^s^^  vnsv><vnvv  snnsn><><n
^><><n><><  vs><n><ns^  ><ns><s><v  n><n><><><
><><s><><^  ^ns><s><nv  v><n><ns><  ><><><s><s
s><sns><><  ^^n^sn^><^  vvsv><vnsv  s><><snssn
ns^nsns^^s  ^^vsn><vv^  vvn><s><nv  ns><snsnns
sn^snsn><n  ^^vn><^^^^  vv><snvvvv  sn><nsn><n
n><n^n><><  ^^^^v^^^^^  vvvvnvvvvv  n><><n><><
"""
f0, f1, f2, target = zip(*(row.split() for row in rows.strip().splitlines()))
model = Model(10, 10)
box = model.box
q = parse(10, 10, [f0, f1, f2])
# Three identical floors give the planar height of one copy.
assert all(set(row) <= set('><ns') for row in target)
t = parse(10, 10, [target] * 3)
for tiling in (q, t):
    assert all(b in box.nb[a] and tiling[b] == a for a, b in enumerate(tiling))
assert model.clean(q) == q
ss = model.single_strands(q)
m = mvals(model, q)
assert not class_has_cut(model, q, m, ss)
assert m[(4, 1), (5, 1)] == -1
for kind, (x, y) in [('U', (3, 3)), ('W', (4, 0))]:
    assert model.site_type(q, x, y) == kind and (x, y) not in ss
    for a, b in ((x-1, y), (x+1, y), (x, y-1), (x, y+1)):
        if 0 <= a < 10 and 0 <= b < 10:
            assert (a, b) not in ss and model.site_type(q, a, b) != kind

h = box.height(q)
g = box.height(t)
differences = Counter(x-y for x, y in zip(h, g))
assert differences == {0: 93, -4: 14, 4: 14}
boundary = {p for p in range(121) if p % 11 in (0, 10) or p // 11 in (0, 10)}
assert all(h[p] == g[p] for p in boundary)
low, up = set(boundary), set(boundary)
for p in sorted(set(range(121)) - boundary):
    i, j = p % 11, p // 11
    moves = model.local_pushes(q, i, j, h)
    if -1 in moves: low.add(p)
    if 1 in moves: up.add(p)
    if h[p] == g[p]: continue
    assert not moves
    sites = [(i-1, j-1), (i, j-1), (i, j), (i-1, j)]
    assert all(s not in ss for s in sites)
    kinds = [model.site_type(q, *s) for s in sites]
    assert all(k == 'C' or k != kinds[r-1] for r, k in enumerate(kinds))

d = planar_dist(10, 10)
assert all(h[a] - h[b] <= d[b][a] for a in low for b in up)
print('H - G:', differences)
print('Interior lowerable, raisable:', len(low-boundary), len(up-boundary))
print('Cut-free, no witness pair')
for name, goal in [('horizontal', straight(box)), ('vertical', [a+10 if a//10%2 == 0 else a-10 for a in range(300)])]:
    height = box.height(goal)
    print('Pushes toward', name, sum(h[p] > height[p] for p in low) + sum(h[p] < height[p] for p in up))
