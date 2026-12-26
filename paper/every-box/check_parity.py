"""Test of the parity lemma as it is stated in the paper: for simple closed curves made of arcs and at most one
inner grid edge, the number of ends at vertices of the curve that lie strictly inside is even.
Also the table of faces and the balance at the vertices (asserted in slab.py).  usage: check_parity.py slabs seed"""
import random, sys
from collections import Counter
from slab import *
from check_parity_lib import curves_of, inside, mid, path

T, rnd = int(sys.argv[1]), random.Random(int(sys.argv[2])); N = Counter()
while N['slabs'] < T:
    a, b = rnd.choice([(3, 3), (3, 4), (4, 4), (5, 4), (5, 5), (6, 5), (6, 6), (7, 8)])
    F = random_slab(a, b, rnd.choice([0, .05, .12, .25]), rnd)
    if F is None: continue
    N['slabs'] += 1
    A, H = arcs(F, a, b)
    for (G, closed) in curves_of(A, a, b, rnd):
        poly = [p for arc in G for p in path(*arc)[:3]] + ([] if closed else [G[-1][2]])
        on = {x for u, s, w in G for x in (u, w)}; used = set(G); i = 0
        for u, s, w in A:
            if (u, s, w) in used: continue
            if inside(mid(path(u, s, w)), poly): i += (w in on) + (u in on)
        for v, s, k in H:
            if v in on and inside((v[0]*.5+(s[0]+.5)*.5, v[1]*.5+(s[1]+.5)*.5), poly): i += 1
        N['curves with a grid edge' if not closed else 'curves of arcs only'] += 1
        N['with a charge inside'] += any(inside((s[0]+.5, s[1]+.5), poly) for _, s, _ in H)
        N['nonzero value'] += i != 0
        assert i % 2 == 0, (a, b, F, G)
print(dict(N), 'no failure')
