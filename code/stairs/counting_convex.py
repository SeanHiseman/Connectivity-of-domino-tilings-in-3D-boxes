# As counting.py, with all convex shapes {v_m <= u_m <= a_m} of the triangle, and then also unions of two of them.   usage: python counting_convex.py l seconds seed
import sys, random, time
from itertools import combinations, product
from collections import Counter
from octant import Matroid, layer
l, sec = int(sys.argv[1]), float(sys.argv[2]); rnd = random.Random(int(sys.argv[3])); L = layer(l); M = Matroid(l); r = M.rank_full; st = Counter(); ix = {u: n for n, u in enumerate(L)}
bit = lambda S: sum(1 << ix[u] for u in S); df = lambda S: len(S)-len(M.basis(sorted(S))); conv = {}
for v in product(range(l+1), repeat=3):
    if sum(v) > l: continue
    for a in product(range(l+1), repeat=3):
        if any(x > y for x, y in zip(v, a)) or sum(a) < l: continue
        S = frozenset(u for u in L if all(x <= y <= z for x, y, z in zip(v, u, a)))
        if S and S not in conv: conv[S] = df(S)
one = [(bit(S), n, S) for S, n in conv.items() if n > 0]; t1 = time.time(); two = {}
for (b, n, S), (c, m, T) in combinations(one, 2):
    if n+m <= 6 and b & c and b & ~c and c & ~b and time.time()-t1 < 200:
        if b | c not in two: two[b | c] = df(S | T)
two = [(b, n) for b, n in two.items() if n > 0]; print('l', l, 'convex shapes', len(one), 'unions', len(two), f'{time.time()-t1:.0f}s', flush=True); t0 = time.time(); shown = 0
while time.time()-t0 < sec:
    H = set(rnd.sample(L, r))
    for _ in range(60):
        b, n, S = rnd.choice(one); room = len(S)-n; out = sorted(H-S); free = sorted(S-H)
        while len(H & S) < room+rnd.choice((0, 0, 0, 1)) and out and free: x = out.pop(rnd.randrange(len(out))); y = free.pop(rnd.randrange(len(free))); H.remove(x); H.add(y)
        h = bit(H); a = M.indep(list(H)); c1 = all((b & ~h).bit_count() >= n for b, n, _ in one); c2 = c1 and all((b & ~h).bit_count() >= n for b, n in two); st['tiling' if a else 'no tiling', 'convex ok' if c1 else 'convex fails', 'unions ok' if c2 else ''] += 1
        if not a and c2 and shown < 3: shown += 1; print('MISSED', sorted(H), flush=True)
print('l', l, dict(st), flush=True)
