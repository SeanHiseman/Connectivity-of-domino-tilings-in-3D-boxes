# Is "the layers < l together with H (a set in layer l) have a tiling" the same as a short list of counting conditions?   (no low walls)
# F = layer l - H = the cells used from below.  Conditions:  |F| = number forced by the rank;
#   strips {u_j <= h} and corners {u_m >= v}:  |F in S| >= |S| - rank(S), the ranks are computed
# usage: python counting.py l all|seconds [seed]
import sys, random, time
from itertools import combinations
from collections import Counter
from octant import Matroid, layer
l, mode = int(sys.argv[1]), sys.argv[2]; rnd = random.Random(int(sys.argv[3]) if len(sys.argv) > 3 else 1); L = layer(l); M = Matroid(l); r = M.rank_full; st = Counter(); st2 = Counter(); bad = []; t0 = time.time()
shapes = [(frozenset(u for u in L if u[j] <= h), f'strip {j} {h}') for j in range(3) for h in range(l)]+[(frozenset(u for u in L if u[m] >= v), f'corner {m} {v}') for m in range(3) for v in range(1, l)]
cond = [(S, len(S)-len(M.basis(sorted(S))), name) for S, name in shapes]; print('l', l, 'need', {name: n for S, n, name in cond if name.split()[1] == '0'}, flush=True); cond = [x for x in cond if x[1] > 0]
single = len(cond); df = {S: n for S, n, _ in cond}; used = Counter()
for (S, n, a), (T, m, b) in combinations(list(cond), 2):
    U = S | T; k = len(U)-len(M.basis(sorted(U)))
    if U not in df and k > max(n, m) and S & T and a[:5] != b[:5]: df[U] = k; cond.append((U, k, a+' + '+b))  # a strip and a corner that overlap
print('l', l, 'single shapes', single, 'strip + corner', len(cond)-single, flush=True)
def test(H):
    H = set(H); a = M.indep(list(H)); one = all(len(S)-len(S & H) >= n for S, n, _ in cond[:single]); st2['caught only by a union'] += one and not a; b = all(len(S)-len(S & H) >= n for S, n, _ in cond); st[a, b] += 1
    if a != b and len(bad) < 5: bad.append(sorted(H)); print('MISMATCH tiling', a, 'conditions', b, sorted(H), flush=True)
if mode == 'all':
    for H in combinations(L, r): test(H)
else:
    while time.time()-t0 < float(mode):
        # walk along the border: swap cells, prefer sets where some condition is tight
        H = set(rnd.sample(L, r))
        for _ in range(60):
            if time.time()-t0 > float(mode): break
            S, n, _n = rnd.choice(cond); room = len(S)-n; inside = H & S; out = sorted(H-S); free = sorted(S-H)
            while len(H & S) < room+rnd.choice((0, 0, 0, 1)) and out and free: x = out.pop(rnd.randrange(len(out))); y = free.pop(rnd.randrange(len(free))); H.remove(x); H.add(y)
            test(H)
print('l', l, 'rank', r, 'conditions', len(cond), 'cells used from below', len(L)-r, {f'tiling {a}, conditions {b}': n for (a, b), n in sorted(st.items())}, dict(st2), f'{time.time()-t0:.0f}s')
