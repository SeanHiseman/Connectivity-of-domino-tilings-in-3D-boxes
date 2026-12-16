"""Section 7 of notes/LAYERS.md: which sets H of layer l give a tiling of the layers < l together with H?  Tests whether a set without a tiling always
breaks |H & F| <= rank(F) for a convex set F = {v_m <= u_m <= a_m} or for a union of two overlapping ones.
True in all tests for l <= 8, false for l = 9 (two_sets.py).   usage: python counting.py l all | seconds [seed]"""
import sys, time, random
from itertools import combinations, product
from collections import Counter
from layers import World, neighbors
l = int(sys.argv[1]); W = World(l+1); L = W.L; rnd = random.Random(int(sys.argv[3]) if len(sys.argv) > 3 else 1); st = Counter(); t0 = time.time(); known = {}
def grow(mate, x):
    prev = {}; todo = [x]
    for y in todo:
        for w in neighbors(y):
            if w in W.white and w not in prev:
                prev[w] = y
                if w not in mate:
                    inv = {b: a for a, b in mate.items()}
                    while w: y = prev[w]; nxt = inv.get(y); mate[w] = y; w = nxt
                    return True
                todo.append(mate[w])
    return False
start = {}; assert all([grow(start, x) for x in W.black])
def rank(S):
    if S not in known: m = dict(start); known[S] = sum([grow(m, x) for x in sorted(S)])
    return known[S]
full = rank(frozenset(L)); convex = {}
for v in product(range(l+1), repeat=3):
    if sum(v) > l: continue
    for a in product(range(l+1), repeat=3):
        S = frozenset(u for u in L if all(x <= y <= z for x, y, z in zip(v, u, a)))
        if S and rank(S) < len(S): convex[S] = rank(S)
def test(H):
    tiling = W.above(W.bits(H)) is not None; broken = any(len(H & S) > r for S, r in convex.items())
    if tiling: assert not broken; st['tiling'] += 1
    elif broken: st['no tiling, convex set'] += 1
    else:
        order = sorted(convex, key=lambda S: len(S-H)/len(S)); two = any(S & T and len((S | T) & H) > rank(S | T) for n, S in enumerate(order) for T in order[:n] if len((S | T)-H) < len(S)+len(T)-convex[S]-convex[T])
        st['no tiling, union of two' if two else 'NOT EXPLAINED'] += 1
        if not two: print('NOT EXPLAINED', sorted(H), flush=True)
if sys.argv[2] == 'all':
    for H in combinations(L, full): test(frozenset(H))
shapes = list(convex)
while sys.argv[2] != 'all' and time.time()-t0 < float(sys.argv[2]):
    # fill one or two sets F almost completely, leaving out cells of the overlap first
    S, T = rnd.choice(shapes), rnd.choice(shapes); U = S | T; out = sorted(U, key=lambda u: (u not in S & T)*rnd.choice((0, 1))+rnd.random())[:rnd.randrange(1, 5)]; H = sorted(U-set(out), key=lambda u: rnd.random())[:full]; rest = sorted(set(L)-U, key=lambda u: rnd.random()); test(frozenset(H+(rest+out)[:full-len(H)]))
print('layer', l, 'cells', len(L), 'size of H', full, 'convex sets with a condition', len(convex), dict(st), f'{time.time()-t0:.0f}s')
