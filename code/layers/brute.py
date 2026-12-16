"""Independent check of layers.World.components: list all tilings of the region, move by flips and trits found directly from the cells,
and compare the number of states and whether the region is connected.   usage: python brute.py t count seed"""
import sys, random
from itertools import product
from layers import World, minus, plus, region_moves
t, count, seed = map(int, sys.argv[1:4]); W = World(t); rnd = random.Random(seed); agree = connected = empty = most = 0
def tilings(left, T, out):
    if not left: out.append(frozenset(T)); return out
    nb = lambda x: [y for m in range(3) for y in (minus(x, m), plus(x, m)) if y in left]; x = min(left, key=lambda x: (len(nb(x)), x))
    for y in nb(x): tilings(left-{x, y}, T+[frozenset((x, y))], out)
    return out
for _ in range(count):
    C = set(rnd.sample(W.top, W.size)); R = frozenset({u for u in product(range(t), repeat=3) if sum(u) < t} | C); Ts = tilings(R, [], []); r = W.components(C); most = max(most, len(Ts))
    if r is None: assert not Ts; empty += 1; agree += 1; continue
    par = {T: T for T in Ts}
    def find(x):
        while par[x] != x: par[x] = par[par[x]]; x = par[x]
        return x
    for a, b in region_moves(R):
        for T in Ts:
            if a <= T: par[find(T)] = find((T-a) | b)
    one = len({find(T) for T in Ts}) == 1; assert len({frozenset(q for q in T if q & C) for T in Ts}) == r[0] and one == (r[1] == 1); agree += 1; connected += one
print('t', t, 'sets', count, 'agree', agree, 'connected', connected, 'without tiling', empty, 'most tilings', most)
