# The regions that really occur when a full box is peeled by levels: W = {level >= s+1} + C, C a subset of level s.  One-cell peeling in a fixed order.
# Table: which single move joins each pair of possible directions.   usage: python slab.py order L M N seconds seed
import sys, random, time
from collections import Counter
from stairs import E, add, box, match, has
from order import ORDERS, linked
if __name__ == '__main__':
    name = sys.argv[1]; L, M, N, sec, seed = map(int, sys.argv[2:7]); B = box(L, M, N); rnd = random.Random(seed); t0 = time.time(); st = Counter(); key = ORDERS[name]; far = (L-1, M-1, N-1); shown = 0
    while time.time()-t0 < sec:
        R = set(B); T = match(R, rnd)
        for c in sorted(B, key=lambda x: (sum(x), key(x))):
            if c not in R: continue
            dirs = [m for m in range(3) if has(R, T, [(c, add(c, E[m]))], rnd)]; res = {}
            for i, j in ((0, 1), (0, 2), (1, 2)):
                if i in dirs and j in dirs:
                    res[i, j] = linked(R, T, c, i, j, rnd); k = 3-i-j; st[res[i, j] or 'none', (i+1, j+1), 'third', 'possible' if k in dirs else 'free' if add(c, E[k]) in R else 'used' if add(c, E[k]) in B else 'outside'] += 1
                    if res[i, j] != 'a': st['not a flip', 'level - (far_i+far_j)', sum(c)-far[i]-far[j], 'to top', sum(far)-sum(c)] += 1
            if res and (all(v is None for v in res.values()) or len(dirs) == 3 and sum(v is None for v in res.values()) > 1): st['FAIL'] += 1; print('FAIL', c, dirs, sorted(R))
            m = rnd.choice(dirs); R -= {c, add(c, E[m])}; T = match(R, rnd, {a: b for a, b in T.items() if a in R and b in R})
    print(name, (L, M, N), *(f'\n   {a}: {b}' for a, b in sorted(st.items(), key=str)), flush=True)
