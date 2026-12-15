# Independent check of Proposition 16 (counterexample to Conjecture 13), including the extension to larger
# bases built from the written construction.  Pushes by localpush.py (four-site test) cross-checked with
# pushes_at; H by the step rule of Section 1; distances by central.Board.
# usage: python counterexample_ext.py Lf Mf     (Lf even, both >= 10)
import sys
from classlocal import Model
from steep_random import class_has_cut, mvals, pushes_at
from localpush import pushes
from central import Board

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
Lf, Mf = int(sys.argv[1]), int(sys.argv[2])
assert Lf % 2 == 0 and Lf >= 10 and Mf >= 10
grids = list(zip(*(r.split() for r in rows.strip().splitlines())))   # floor0, floor1, floor2, P
D = {'>': (1, 0, 0), '<': (-1, 0, 0), 'n': (0, 1, 0), 's': (0, -1, 0), '^': (0, 0, 1), 'v': (0, 0, -1)}
# cell -> partner cell, cells (x, y, z); P uses z = 0 only
T, P = {}, {}
for z in range(3):
    for r, row in enumerate(grids[z]):
        for x, ch in enumerate(row):
            y = 9 - r; dx, dy, dz = D[ch]; T[x, y, z] = (x + dx, y + dy, z + dz)
for r, row in enumerate(grids[3]):
    for x, ch in enumerate(row):
        y = 9 - r; dx, dy, _ = D[ch]; P[x, y, 0] = (x + dx, y + dy, 0)

def put(x, y, x2, y2):
    for mp in (T, P): mp[x, y, 0] = (x2, y2, 0); mp[x2, y2, 0] = (x, y, 0)
def fill(x, y):
    T[x, y, 1] = (x, y, 2); T[x, y, 2] = (x, y, 1)
for x in range(10, Lf):
    for y in range(0, 10, 2): put(x, y, x, y + 1); fill(x, y); fill(x, y + 1)
for y in range(10, Mf):
    for x in range(0, Lf, 2): put(x, y, x + 1, y); fill(x, y); fill(x + 1, y)
def flip(a, b, c, d):
    """replace dominoes a-b, c-d (parallel, adjacent) by a-c, b-d, in P and on floor 0 of T."""
    for mp in (T, P):
        assert mp[a + (0,)] == b + (0,) and mp[c + (0,)] == d + (0,), (a, b, c, d)
        mp[a + (0,)] = c + (0,); mp[c + (0,)] = a + (0,); mp[b + (0,)] = d + (0,); mp[d + (0,)] = b + (0,)
for k, c in enumerate(range(9, Lf - 1)):
    r = 6 if k % 2 == 0 else 8
    flip((c, r), (c, r + 1), (c + 1, r), (c + 1, r + 1))
for k, r in enumerate(range(9, Mf - 1)):
    c = 0 if k % 2 == 0 else 2
    flip((c, r), (c + 1, r), (c, r + 1), (c + 1, r + 1))

model = Model(Lf, Mf); box = model.box
idx = lambda x, y, z: x + Lf * (y + Mf * z)
q = [None] * (Lf * Mf * 3)
for (x, y, z), (a, b, c) in T.items(): q[idx(x, y, z)] = idx(a, b, c)
assert None not in q and all(q[q[i]] == i for i in range(len(q)))
assert model.clean(q) == q
ss = model.single_strands(q)
m = mvals(model, q)
print(Lf, Mf, 'cut:', class_has_cut(model, q, m, ss))

B = Board(Lf, Mf); W1 = Lf + 1
partP = [None] * (Lf * Mf)
for (x, y, _), (a, b, _) in P.items(): partP[x + Lf * y] = a + Lf * b
G = B.height(partP)
def m_edge(s, t):
    (x, y), (a, b) = s, t
    return sum(sg for z, sg in ((0, 1), (1, -1), (2, 1)) if T[x, y, z] == (a, b, z))
H = [0] * B.nc
for u, v, k, d in B.tree:
    p_, r_, e, s = B.steps[k]
    mm = 0 if e is None else m_edge((e[0] % Lf, e[0] // Lf), (e[1] % Lf, e[1] // Lf))
    H[v] = H[u] + d * s * (1 - 4 * mm)
diff = [H[c] - G[c] for c in range(B.nc)]
from collections import Counter
print('H - G:', dict(Counter(diff)), 'support inside the original 10x10:',
      all(diff[c] == 0 or (c % W1 < 10 and c // W1 < 10) for c in range(B.nc)))

# states for localpush: ('C', d0, d1, d2) / ('U', d0) / ('W', d2), directions E N W S
DIRS = {(1, 0): 0, (0, 1): 1, (-1, 0): 2, (0, -1): 3}
def state(x, y):
    t = model.site_type(q, x, y)
    dirz = lambda z: DIRS[(T[x, y, z][0] - x, T[x, y, z][1] - y)]
    if t == 'C': return ('C', dirz(0), dirz(1), dirz(2))
    if t == 'U': return ('U', dirz(0))
    return ('W', dirz(2))
canon = all(model.site_type(q, *s) == 'U' for s in ss)
hm = box.height(q)
low, up = set(), set()
disagree = 0
for j in range(1, Mf):
    for i in range(1, Lf):
        sites = [(i - 1, j - 1), (i, j - 1), (i, j), (i - 1, j)]
        a = frozenset(pushes_at(model, q, ss, hm, i, j))
        if canon:
            b = pushes([state(*s) for s in sites], [s in ss for s in sites], i, j)
            disagree += a != b
        c = i + W1 * j
        if -1 in a: low.add(c)
        if 1 in a: up.add(c)
bd = {c for c in range(B.nc) if c % W1 in (0, Lf) or c // W1 in (0, Mf)}
print('canonical:', canon, 'localpush disagreements:', disagree)
toward = sum(1 for c in low if diff[c] > 0) + sum(1 for c in up if diff[c] < 0)
print('pushes toward G:', toward)
A = low | bd; Bs = up | bd
wit = sum(1 for a in A for b in Bs if not (a in bd and b in bd) and H[a] - H[b] > B.D[b, a])
print('witness pairs:', wit, '| interior lowerable, raisable:', len(low), len(up))
