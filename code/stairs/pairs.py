# For one-cell peeling in a fixed order: for each pair of possible directions of the next cell, which single move joins them.
# usage: python pairs.py order L M N seconds seed
import sys, random, time
from collections import Counter
from stairs import E, add, box, match, has, random_filter
from order import ORDERS, linked
name = sys.argv[1]; L, M, N, sec, seed = map(int, sys.argv[2:7]); B = box(L, M, N); rnd = random.Random(seed); t0 = time.time(); st = Counter(); key = ORDERS[name]
while time.time()-t0 < sec:
    W = random_filter(B, rnd); T = match(W, rnd) if W else None
    if not T: continue
    s = min(map(sum, W)); C = sorted((x for x in W if sum(x) == s), key=key); R = set(W)
    for c in C:
        dirs = [m for m in range(3) if has(R, T, [(c, add(c, E[m]))], rnd)]; res = {}
        for i, j in ((0, 1), (0, 2), (1, 2)):
            if i in dirs and j in dirs: res[i, j] = linked(R, T, c, i, j, rnd); k = 3-i-j; st[(i+1, j+1), res[i, j] or 'none', 'third', 'possible' if k in dirs else 'free' if add(c, E[k]) in R else 'used' if add(c, E[k]) in B else 'outside'] += 1
        if len(dirs) == 3: st['triple', sum(v is None for v in res.values()), 'pairs not joined'] += 1
        if len(res) and (all(v is None for v in res.values()) or len(dirs) == 3 and sum(v is None for v in res.values()) > 1): st['FAIL'] += 1; print('FAIL', c, dirs, sorted(R))
        m = rnd.choice(dirs); R -= {c, add(c, E[m])}; T = match(R, rnd, {a: b for a, b in T.items() if a in R and b in R})
print(name, (L, M, N), *(f'\n   {a}: {b}' for a, b in sorted(st.items(), key=str)), flush=True)
