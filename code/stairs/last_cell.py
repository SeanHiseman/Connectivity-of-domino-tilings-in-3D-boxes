# Which cell c is safe as the LAST cell of a layer?  States with C = {c}; H random bases + 1 (many weightings; c-d and c-g both possible).
# Reports the positions c = D (sorted) for which some H makes the region fail.   usage: python last_cell.py t seconds seed
import sys, random, time
from collections import Counter, defaultdict
sys.argv, args = [sys.argv[0], sys.argv[1], '0', sys.argv[3], '1'], sys.argv
from bad_states import *
sec = float(args[2]); t0 = time.time(); tried = Counter(); both = Counter(); fail = Counter(); ex = {}
cs = [c for c in LT if c[0] <= c[1] <= c[2]]
while time.time()-t0 < sec:
    c = rnd.choice(cs); a = lambda *m: tuple(v-(n in m) for n, v in enumerate(c)); ds = [m for m in range(3) if c[m]]
    if len(ds) < 2: continue
    i, j = rnd.sample(ds, 2); d, g = a(i), a(j); C = {c}; W = WU; mode = rnd.random(); w = [rnd.choice((0, 0, 1, 3, -1)) for _ in range(3)]; nz = rnd.choice((.01, .5, 2, 6))
    key = {u: sum(x*y for x, y in zip(w, u))+rnd.random()*nz for u in L}
    if mode < .6:  # corner parallelogram X first
        for u in L:
            if u[i] < c[i] and u[j] < c[j]: key[u] -= 1000
    if rnd.random() < .5:  # f is a hole
        k = 3-i-j
        if c[k]: key[a(k)] += 2000
    key[g] -= 1500; mate = {}; inv = {}
    def aug(x0):
        prev = {}; todo = [x0]
        for x in todo:
            for q in up(x)+down(x):
                if q in W and q not in prev:
                    prev[q] = x
                    if q not in mate:
                        while q: x = prev[q]; nxt = inv.get(x); mate[q] = x; inv[x] = q; q = nxt
                        return True
                    todo.append(mate[q])
        return False
    for x in BK: aug(x)
    H = set()
    for x in sorted(L, key=key.get):
        if x == d: continue
        if len(mate) == len(W): break
        if aug(x): H.add(x)
    if len(mate) < len(W): continue
    tried[c] += 1; M = dict(mate); M[c] = d; H.add(d); dirs, links, ok = analyse(C, H, M, c)
    if len(dirs) > 1: both[c] += 1
    if not ok: fail[c] += 1; ex.setdefault(c, (dirs, sorted(H)))
print('t', t, {c: (both[c], fail[c]) for c in cs if both[c]}, flush=True)
for c, (dirs, H) in sorted(ex.items()): print('  c', c, 'directions', dirs); print('\n'.join('    '+r for r in draw(set(H), t-1)))
