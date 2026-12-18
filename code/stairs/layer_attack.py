# Directed attacks on the Layer Claim (layer_claim.py).   usage: [FAR=a,b,c] python layer_attack.py t ring|few seconds seed
# ring: C contains all cells of layer t around one or more missing cells (closed cycles of 12, 18, ... cells), the rest random.
# few:  annealing on C toward few matchings (at least 2): small graphs are the most likely to fall apart.
import sys, math
kind, budget, seed = sys.argv[2], float(sys.argv[3]), sys.argv[4]; sys.argv = [sys.argv[0], sys.argv[1], '1', seed]
from layer_claim import *
CAP = 60000; st = Counter(); t0 = time.time(); small = Counter(); S = set(LT)
def near(u): return [w for m in range(3) for n in range(3) if m != n for w in [minus(plus(u, m), n)] if w in S]
def count(C):
    """upper bound on the work: number of injective partner choices, cut off"""
    states = [0]
    for c in sorted(C):
        states = [F | 1 << idx[minus(c, m)] for F in states for m in range(3) if c[m] and not F >> idx[minus(c, m)] & 1]
        if len(states) > CAP*6: return None
    return len(states)
def check(C):
    if count(C) is None: st['too large'] += 1; return None
    r = components(C)
    if r is None: st['no tiling'] += 1; return None
    st['sets C'] += 1; small[min(r[0], 10)] += 1
    if r[1] > 1: st['DISCONNECTED'] += 1; print('DISCONNECTED t', t, 'C', sorted(C), r[:2], flush=True)
    return r[0]
if kind == 'ring':
    while time.time()-t0 < budget:
        hole = {rnd.choice(LT)}
        for _ in range(rnd.choice((0, 0, 0, 1, 2, 3))): hole.add(rnd.choice([w for u in hole for w in near(u)]))
        ring = {w for u in hole for w in near(u)}-hole
        if len(ring) > need: continue
        w = [rnd.choice((0, 0, 1, 2, 3, -1, -2)) for _ in range(3)]; nz = rnd.choice((.01, .5, 2, 6, 50)); rest = sorted(S-ring-hole, key=lambda u: sum(x*y for x, y in zip(w, u))+rnd.random()*nz)
        check(ring | set(rest[:need-len(ring)]))
else:
    while time.time()-t0 < budget:
        C = set(rnd.sample(LT, need)); v = check(C); T = 1.0
        for step in range(400):
            if time.time()-t0 > budget: break
            D = (C-{rnd.choice(sorted(C))}); D.add(rnd.choice(sorted(S-D))); w = check(D) if D != C else v; T *= .99
            if w is not None and w >= 2 and (v is None or v < 2 or w <= v or rnd.random() < (v/w)**(1/T)): C, v = D, w
            elif w is not None and v is None: C, v = D, w
            elif v is None and w is None and rnd.random() < .5: C = D
print('t', t, kind, 'box', box if 'box' in globals() else os.environ.get('FAR', 'none'), dict(st), 'graphs by size (10 = 10 or more)', dict(sorted(small.items())), f'{time.time()-t0:.0f}s', flush=True)
