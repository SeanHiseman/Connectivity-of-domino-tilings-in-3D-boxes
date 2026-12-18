# The counterexample region of 2026-12-16 (D = (1,4,1), t = 6): list the whole flip/trit component of a tiling with c-d, and see whether c-g occurs in it.
# Moves are found directly: 2x2x1 blocks and 2x2x2 cubes without two opposite corners.   usage: python bad_component.py [cap]
import sys, random
from itertools import product
from stairs import E, add, match
D = (1, 4, 1); H = [(0, 0, 5), (0, 1, 4), (0, 2, 3), (0, 3, 2), (0, 4, 1), (1, 3, 1), (2, 3, 0), (3, 2, 0), (4, 1, 0), (5, 0, 0)]; t = 6; cap = int(sys.argv[1]) if len(sys.argv) > 1 else 2000000
cells = [u for u in product(range(t), repeat=3) if sum(u) <= t-2]+H+[D]; R = set(cells); idx = {x: n for n, x in enumerate(sorted(R))}; rnd = random.Random(1)
moves = []
for q in product(range(-1, t+1), repeat=3):
    for m, n in ((0, 1), (0, 2), (1, 2)):
        a, b, c, d = q, add(q, E[m]), add(q, E[n]), add(add(q, E[m]), E[n])
        if {a, b, c, d} <= R: moves.append((frozenset({frozenset((a, b)), frozenset((c, d))}), frozenset({frozenset((a, c)), frozenset((b, d))})))
    for lo in product((0, 1), repeat=3):
        if lo[0]: continue
        miss = {tuple(x+y for x, y in zip(q, lo)), tuple(x+1-y for x, y in zip(q, lo))}; hexa = [tuple(x+y for x, y in zip(q, v)) for v in product((0, 1), repeat=3)]; hexa = [x for x in hexa if x not in miss]
        if not set(hexa) <= R: continue
        edges = [frozenset((x, y)) for x in hexa for y in hexa if x < y and sum(abs(i-j) for i, j in zip(x, y)) == 1]; st = min(hexa); nb = [e for e in edges if st in e]; pm = []
        for e0 in nb:
            rest = [e for e in edges if not e & e0]; pm.append(frozenset([e0]+[e for e in rest if any(not (e & f) and len(e | f | e0) == 6 for f in rest)]))
        moves.append(tuple(pm))
ids = {}; M = []
for a, b in moves:
    f = lambda s: sum(1 << ids.setdefault(e, len(ids)) for e in s); M.append((f(a), f(b)))
def component(T):
    s = sum(1 << ids.setdefault(frozenset((x, y)), len(ids)) for x, y in T.items() if x < y); seen = {s}; todo = [s]
    for x in todo:
        for a, b in M:
            if x & a == a: y = x ^ a ^ b
            elif x & b == b: y = x ^ a ^ b
            else: continue
            if y not in seen:
                seen.add(y); todo.append(y)
                if len(seen) > cap: return seen, False
    return seen, True
d, g = (0, 4, 1), (1, 3, 1)
for dirn in (d, g):
    T = match(R-{D, dirn}, rnd); T[D] = dirn; T[dirn] = D; comp, done = component(T); bd, bg = (ids.get(frozenset((D, y)), None) for y in (d, g))
    print('start c-d' if dirn == d else 'start c-g', 'component', len(comp), 'complete' if done else 'cut off', 'with c-d', sum(x >> bd & 1 for x in comp) if bd is not None else 0, 'with c-g', sum(x >> bg & 1 for x in comp) if bg is not None else 0, flush=True)
