# Check of Lemma C (STAIRS.md): Case I with D_i = D_j = 1, the cells c+e_i-e_j and c+e_j-e_i not in R, c-d and c-g both possible.
# Then g-h is forced by c-d, d-b is forced by c-g, and R has a tiling with c-d, g-h and b-r or b-f.  Proved for D_k <= 3, also tested for D_k = 4, 5.
# Holes and the other lowest cells are random (any subset of level s+1, any subset of level s not touching X).
# usage: python lemma_c.py seconds seed
import sys, random, time
from collections import Counter
from stairs import E, add, box, match, has
from stress_sealed import cover
sec, seed = float(sys.argv[1]), int(sys.argv[2]); rnd = random.Random(seed); t0 = time.time(); st = Counter()
while time.time()-t0 < sec:
    Dk = rnd.randrange(0, 6); c = (rnd.randrange(6), rnd.randrange(6), 1+rnd.randrange(2)); s = sum(c); B = box(c[0]+2, c[1]+2, c[2]+Dk+1); d, g, f = (add(c, e) for e in E); l = (c[0]+1, c[1]+1, c[2]-1)
    off = {c, (c[0]+1, c[1]-1, c[2]), (c[0]-1, c[1]+1, c[2])} | {add(l, tuple(-v for v in e)) for e in E}; pr = rnd.choice((0, 0, .2, .6, 1))
    C = {x for x in B if sum(x) == s and x not in off and rnd.random() < pr}; R0 = {x for x in B if sum(x) > s} | C | {c}
    blacks = [x for x in R0 if (sum(x)-s) % 2]; whites = [x for x in R0 if (sum(x)-s) % 2 == 0 and x != c]
    T = cover(R0-{c, d}, [x for x in blacks if sum(x) > s+1 or x in (l, g)], whites, rnd)
    if T is None: st['no tiling with c-d'] += 1; continue
    R = set(T) | {c, d}; T = {**T, c: d, d: c}
    if not has(R, T, [(c, g)], rnd): st['c-g impossible', 'D_k', Dk] += 1; continue
    p, b, h = add(d, E[1]), add(d, E[2]), add(g, E[2]); r = add(p, E[2]); ok = has(R, T, [(c, d), (g, h), (b, r)], rnd) or has(R, T, [(c, d), (g, h), (b, f)], rnd)
    st['both possible', 'D_k', Dk, 'g-h forced', T[g] == h, 'tiling with b-r or b-f', ok] += 1
print(*(f'{a}: {b}' for a, b in sorted(st.items(), key=str)), sep='\n', flush=True)
