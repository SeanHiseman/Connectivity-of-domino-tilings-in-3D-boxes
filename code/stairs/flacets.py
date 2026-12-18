# The irredundant conditions |H & F| <= rank(F) of the layer matroid: flats F with M|F and M/F connected.  Found from random circuits: F = closure of a circuit.
# usage: python flacets.py l seconds seed [show]
import sys, random, time
from itertools import permutations
from collections import Counter, defaultdict
from octant import layer, up, down, draw
l, sec, seed = int(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3]); show = int(sys.argv[4]) if len(sys.argv) > 4 else 0; rnd = random.Random(seed); L = layer(l); t0 = time.time()
nb = {x: up(x)+(down(x) if sum(x) < l else []) for k in range(l, -1, -2) for x in layer(k)}
class Mat:
    def __init__(s): s.mate = {}; s.inv = {}
    def copy(s): m = Mat(); m.mate = dict(s.mate); m.inv = dict(s.inv); return m
    def add(s, x):
        """True if x can be added; otherwise the set of layer-l cells reached (the circuit minus x)"""
        prev = {}; todo = [x]
        for y in todo:
            for w in nb[y]:
                if w not in prev:
                    prev[w] = y
                    if w not in s.mate:
                        while w: y = prev[w]; nxt = s.inv.get(y); s.mate[w] = y; s.inv[y] = w; w = nxt
                        return True
                    todo.append(s.mate[w])
        return frozenset(y for y in todo if sum(y) == l)
base = Mat()
for k in range(l-2, -1, -2):
    for x in layer(k): assert base.add(x) is True
def closure_and_type(C):
    m = base.copy(); F = set()
    for x in sorted(C): m.add(x)
    F = {x for x in L if x in C or m.copy().add(x) is not True}; b = m
    out = [x for x in L if x not in F]; B = []; rest = []
    for x in rnd.sample(out, len(out)):
        (B if b.add(x) is True else rest).append(x)
    # connectivity of M/F
    par = {x: x for x in out}
    def find(x):
        while par[x] != x: x = par[x]
        return x
    for x in rest:
        for y in b.copy().add(x):
            if y in par and y != x: par[find(y)] = find(x)
    return frozenset(F), len({find(x) for x in out}) <= 1
canon = lambda F: min(tuple(sorted(tuple(u[p[n]] for n in range(3)) for u in F)) for p in permutations(range(3)))
seen = {}; hits = Counter(); circ = set()
while time.time()-t0 < sec:
    w = [rnd.choice((0, 0, 1, 2, 3, -1, -2)) for _ in range(3)]; nz = rnd.choice((.01, .5, 2, 6, 50)); w2 = [rnd.choice((0, 1, 2, -1)) for _ in range(3)]; mode = rnd.random()
    key = {u: (min(sum(x*y for x, y in zip(w, u)), sum(x*y for x, y in zip(w2, u))) if mode < .5 else sum(x*y for x, y in zip(w, u)))+rnd.random()*nz for u in L}; m = base.copy()
    if rnd.random() < .7:
        box = lambda: (lambda v, a: {u for u in L if all(p <= q <= r for p, q, r in zip(v, u, a))})([rnd.choice((0, 0, 0, 1, 2, 3, 4, 5)) for _ in range(3)], [rnd.choice((l, l, l, 0, 1, 2, 3, 4, 5, 6)) for _ in range(3)])
        S = set().union(*(box() for _ in range(rnd.choice((1, 1, 2, 3)))))
        if rnd.random() < .3: S = set(L)-S
        for u in S: key[u] -= 1000
    for x in sorted(L, key=key.get):
        r = m.add(x)
        if r is not True:
            c = canon(r)
            if c in circ: continue
            circ.add(c); F, con = closure_and_type(r); c = canon(F)
            if len(F) < len(L): seen[c] = con; hits[c] += 1
fl = [c for c in seen if seen[c]]; print('l', l, 'circuits up to symmetry', len(circ), 'connected flats', len(seen), 'of these irredundant (M/F connected)', len(fl), 'least hits', min(hits[c] for c in fl))
def hexagon(F): v = [min(u[m] for u in F) for m in range(3)]; a = [max(u[m] for u in F) for m in range(3)]; return len([u for u in L if all(x <= y <= z for x, y, z in zip(v, u, a))]) == len(F)
print('  F convex', sum(hexagon(c) for c in fl), 'complement convex', sum(hexagon([u for u in L if u not in set(c)]) for c in fl), 'neither', sum(not hexagon(c) and not hexagon([u for u in L if u not in set(c)]) for c in fl), flush=True)
pics = [draw(set(c), l)+[('F' if hexagon(c) else '-')+('G' if hexagon([u for u in L if u not in set(c)]) else '-')+' '+str(hits[c])] for c in sorted(fl, key=len) if hexagon([u for u in L if u not in set(c)]) < (show < 900)][:show]
for i in range(0, len(pics), 7):
    for r in range(l+2): print('   '.join(p[r].ljust(2*l+1) for p in pics[i:i+7]))
    print()
