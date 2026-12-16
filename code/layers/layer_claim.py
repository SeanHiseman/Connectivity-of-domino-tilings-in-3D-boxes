"""Tests of the Layer Claim (notes/LAYERS.md).   usage: python layer_claim.py t all | random | rings | few [seconds] [seed] [a,b,c]
all     every set C of layer t                        random  sets C chosen by random linear weights plus noise
rings   C contains all neighbors (in layer t) of some missing cells         few  annealing on C toward few states (repeated sets count again)
a,b,c   far distances of the cell 000: the box with sides a+1, b+1, c+1 (default: no low walls)"""
import sys, time, random
from itertools import combinations
from collections import Counter
from layers import World, minus, plus
args = sys.argv[1:]+[None]*5; t, mode, sec, seed = int(args[0]), args[1], float(args[2] or 60), int(args[3] or 1); far = tuple(map(int, args[4].split(','))) if args[4] else None
W = World(t, far); rnd = random.Random(seed); st = Counter(); sizes = Counter(); t0 = time.time(); top = set(W.top); LIMIT = 360000
def check(C):
    n = [0]
    for c in sorted(C) if mode != 'all' else ():
        n = [F | 1 << W.idx[minus(c, m)] for F in n for m in range(3) if c[m] and not F >> W.idx[minus(c, m)] & 1]
        if len(n) > LIMIT: st['skipped, too large'] += 1; return None
    r = W.components(C)
    if r is None: st['no tiling'] += 1; return None
    st['connected' if r[1] == 1 else 'DISCONNECTED'] += 1; sizes[min(r[0], 10)] += 1
    if r[1] > 1: print('DISCONNECTED', sorted(C), r, flush=True)
    return r[0]
def weighted(cells, n):
    w = [rnd.choice((0, 0, 1, 2, 3, -1, -2)) for _ in range(3)]; nz = rnd.choice((.01, .5, 2, 6, 50)); return set(sorted(cells, key=lambda u: sum(x*y for x, y in zip(w, u))+rnd.random()*nz)[:n])
def near(u): return [w for m in range(3) for n in range(3) if m != n for w in [minus(plus(u, m), n)] if w in top]
if mode == 'all':
    for C in combinations(W.top, W.size): check(C)
while mode != 'all' and time.time()-t0 < sec:
    if mode == 'random': check(weighted(W.top, W.size))
    elif mode == 'rings':
        hole = {rnd.choice(W.top)}
        for _ in range(rnd.choice((0, 0, 0, 1, 2, 3))): hole.add(rnd.choice([w for u in sorted(hole) for w in near(u)]))
        ring = {w for u in hole for w in near(u)}-hole
        if len(ring) <= W.size: check(ring | weighted(sorted(top-ring-hole), W.size-len(ring)))
    else:
        C = set(rnd.sample(W.top, W.size)); v = check(C); T = 1.0
        for _ in range(400):
            if time.time()-t0 > sec: break
            D = C-{rnd.choice(sorted(C))}; D.add(rnd.choice(sorted(top-C))); w = check(D); T *= .99
            if w is None: C = D if v is None and rnd.random() < .5 else C
            elif v is None or (w >= 2 and (v < 2 or w <= v or rnd.random() < (v/w)**(1/T))): C, v = D, w
print('t', t, 'box', tuple(a+1 for a in far) if far else 'no low walls', mode, 'cells in C', W.size, dict(st), 'states (10 = 10 or more)', dict(sorted(sizes.items())), f'{time.time()-t0:.0f}s')
