# Directed attack on the rule "corner first": peel a cell c of C with the largest max(c).  Reachable states: every remaining cell has max <= m, and the holes are
# partners of peeled cells with max >= m, so every hole v has max(v) >= m-1, and the holes can be matched into cells with max >= m outside C.
# Random such states, strongly structured.  Report cells with max(c) = m that are not joined.   usage: python corner_first.py t seconds seed
# environment: CONTROL=1 drops the rule (holes anywhere), FAR=a,b,c puts low walls (box with sides a+1, b+1, c+1)
import os, sys, random, time
from collections import Counter
sys.argv, args = [sys.argv[0], sys.argv[1], '0', sys.argv[3], '1'], sys.argv
from bad_states import *
sec = float(args[2]); t0 = time.time(); fail = Counter(); dead = Counter(); dump = set(); shown = 0
def weights(cells):
    w = [rnd.choice((0, 0, 1, 2, 3, -1, -2)) for _ in range(3)]; nz = rnd.choice((.01, .5, 2, 6)); return {u: sum(x*y for x, y in zip(w, u))+rnd.random()*nz for u in cells}
levels = sorted({max(u) for u in LT})
def boost(key, c):
    """the features of the known counterexample: fill the sealing triangle X first, want c-e_i and c-e_j in H, often make the third cell a hole"""
    ds = [q for q in range(3) if c[q]]
    if len(ds) < 2 or rnd.random() < .1: return
    i, j = rnd.sample(ds, 2); k = 3-i-j; a = lambda q: tuple(v-(n == q) for n, v in enumerate(c))
    if rnd.random() < .7:
        for u in key:
            if u[i] < c[i] and u[j] < c[j]: key[u] -= 1000
    if a(k) in key and rnd.random() < .6: key[a(k)] += 2000
    for q in (i, j):
        if a(q) in key: key[a(q)] -= 1500
while time.time()-t0 < sec:
    m = rnd.choice(levels); top = [u for u in LT if max(u) == m]; pool = [u for u in LT if max(u) <= m]; c = rnd.choice(top); n = min(len(pool), rnd.choice((1, 1, 1, 2, 2, 3, 4, 6, 8, 12))); kw = weights(pool)
    if rnd.random() < .5:  # keep the sector between c and a corner empty
        k = max(range(3), key=lambda q: c[q]); i, j = (q for q in range(3) if q != k); pool = [u for u in pool if u == c or u[i] > c[i] or u[j] > c[j]]
    C = {c} | set(sorted(pool, key=kw.get)[:n-1]); W = WU | C; key = weights(L); boost(key, c); mate = {}; inv = {}; H = set()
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
    inner = [] if 'CONTROL' in os.environ else [x for x in L if max(x) < m-1]; good = all(aug(x) and not H.add(x) for x in inner)
    if not good: st['inner cells do not fit'] += 1; continue
    for x in sorted((x for x in L if x not in H), key=key.get):
        if len(mate) == len(W): break
        if aug(x): H.add(x)
    if len(mate) < len(W): st['no state'] += 1; continue
    holes = set(L)-H; low = {u for u in LT if (max(u) >= m or 'CONTROL' in os.environ) and u not in C}; pm = {}
    def hm(v, vis):
        for u in down(v):
            if u in low and u not in vis:
                vis.add(u)
                if u not in pm or hm(pm[u], vis): pm[u] = v; return True
        return False
    if not all(hm(v, set()) for v in holes): st['holes not reachable'] += 1; continue
    st['states'] += 1; st['cells left', len(C)] += 1
    for x in C:
        if max(x) < m: continue
        dirs, links, ok = analyse(C, H, mate, x); st['checks'] += 1; st['directions', len(dirs)] += 1
        for l in links.values(): st['link', l] += 1
        if not ok:
            fail[tuple(sorted(x)), len(C)] += 1
            dump.add((tuple(sorted(C)), tuple(sorted(H)), x)); alt = [y for y in C if analyse(C, H, mate, y)[2]]; st['failing cell, another works' if alt else 'DEAD: no cell works'] += 1
            if not alt: dead[tuple(sorted(tuple(sorted(y)) for y in C))] += 1
            if shown < 3 and not alt: shown += 1; print('DEAD', 'C', sorted(C), 'dirs', [(y, analyse(C, H, mate, y)[:2]) for y in sorted(C)]); print('\n'.join('    '+r+'      '+q for r, q in zip(draw(H, t-1)+[''], draw(C, t))), flush=True)
print('t', t, 'box', tuple(x+1 for x in FAR) if 'FAR' in os.environ else 'no low walls', {str(a): b for a, b in sorted(st.items(), key=str)}, 'FAILURES', dict(fail), 'DEAD', dict(dead), flush=True)

if 'DUMP' in os.environ:
    with open(os.environ['DUMP'], 'w') as fh:
        for q in sorted(dump): print((t, *q), file=fh)
