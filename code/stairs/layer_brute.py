# Independent check of layer_claim.py: list all tilings of the region, find the components under flips and trits directly (2x2x1 blocks; 2x2x2 cubes
# without two opposite corners) and compare the number of matchings of C and the number of components.   usage: python layer_brute.py t count seed
import sys, random
from itertools import product, combinations
n_sets, seed = int(sys.argv[2]), sys.argv[3]; sys.argv = [sys.argv[0], sys.argv[1], '1', seed]
from layer_claim import *
add = lambda a, b: tuple(x+y for x, y in zip(a, b)); E = ((1, 0, 0), (0, 1, 0), (0, 0, 1)); r2 = random.Random(int(seed)+99)
def region_moves(R):
    out = []
    for q in product(range(-1, t+1), repeat=3):
        for m, n in ((0, 1), (0, 2), (1, 2)):
            a, b, c, d = q, add(q, E[m]), add(q, E[n]), add(add(q, E[m]), E[n])
            if {a, b, c, d} <= R: out.append(({frozenset((a, b)), frozenset((c, d))}, {frozenset((a, c)), frozenset((b, d))}))
        cube = [add(q, v) for v in product((0, 1), repeat=3)]
        for v in product((0, 1), repeat=3):
            if v[0]: continue
            miss = {add(q, v), add(q, tuple(1-x for x in v))}; six = [x for x in cube if x not in miss]
            if not set(six) <= R: continue
            es = [frozenset(p) for p in combinations(six, 2) if sum(abs(a-b) for a, b in zip(*p)) == 1]; pm = [set(p) for p in combinations(es, 3) if len(frozenset().union(*p)) == 6]; assert len(pm) == 2; out.append(tuple(pm))
    return out
def tilings(R):
    res = []
    def go(left, T):
        if not left: res.append(frozenset(T)); return
        x = min(left, key=lambda x: (sum(add(x, e) in left or tuple(a-b for a, b in zip(x, e)) in left for e in E), x))
        for e in E:
            for y in (add(x, e), tuple(a-b for a, b in zip(x, e))):
                if y in left: go(left-{x, y}, T+[frozenset((x, y))])
    go(frozenset(R), []); return res
inner = [u for l in range(t) for u in layer(l)]; agree = tot = biggest = 0; single = 0
pool = list(combinations(LT, need)) if t < 5 else None
for _ in range(n_sets):
    C = r2.choice(pool) if pool else tuple(sorted(r2.sample(LT, need)))
    r = components(C); R = set(inner) | set(C); Ts = tilings(R); tot += 1; biggest = max(biggest, len(Ts))
    if r is None: assert not Ts; agree += 1; continue
    ms = {frozenset(d for d in T if any(x in C for x in d)) for T in Ts}; mv = region_moves(R); par = {T: T for T in Ts}
    def find(x):
        while par[x] != x: par[x] = par[par[x]]; x = par[x]
        return x
    for T in Ts:
        for a, b in mv:
            if a <= T: par[find(T)] = find((T-a) | b)
    comps = len({find(T) for T in Ts}); assert len(ms) == r[0], (C, len(ms), r[:2]); assert (comps == 1) == (r[1] == 1), (C, comps, r[:2]); agree += 1; single += comps == 1
print('t', t, 'sets', tot, 'agree', agree, 'connected', single, 'most tilings', biggest, flush=True)
