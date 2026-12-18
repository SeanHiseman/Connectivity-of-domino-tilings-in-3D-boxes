# Regions as in choose.py.  For every remaining lowest cell c and pair (i, j) with both directions possible and no flip: is it the triangle case
# (Case I: closure of p is X = {level s+1, x_i > c_i, x_j > c_j}) or not (Case II)?  Table by the distances D_i, D_j, D_k and by the number of remaining cells.
# usage: python sealed_where.py L M N seconds seed
import sys, random, time
from collections import Counter
from stairs import E, add, box, match, has
from order import linked
from tight_sets import closure
L, M, N, sec, seed = map(int, sys.argv[1:6]); B = box(L, M, N); rnd = random.Random(seed); t0 = time.time(); st = Counter(); far = (L-1, M-1, N-1)
while time.time()-t0 < sec:
    T0 = match(B, rnd); s = rnd.randrange(1, sum(far)-1); W = {x for x in B if sum(x) >= s and sum(T0[x]) >= s}; C = [x for x in W if sum(x) == s]; rnd.shuffle(C)
    if rnd.random() < .7: w = [rnd.random()-.5 for _ in range(3)]; C.sort(key=lambda x: sum(a*b for a, b in zip(w, x)))
    R = set(W); T = {a: b for a, b in T0.items() if a in W}
    for n, c0 in enumerate(C):
        for c in C[n:]:
            dirs = [m for m in range(3) if has(R, T, [(c, add(c, E[m]))], rnd)]; D = [a-b for a, b in zip(far, c)]
            for i in range(3):
                for j in range(i):
                    if i not in dirs or j not in dirs: continue
                    d, g = add(c, E[i]), add(c, E[j]); p = add(d, E[j]); k = 3-i-j; st['pairs'] += 1
                    if has(R, T, [(c, d), (g, p)], rnd): continue
                    Y = R-{c, d}; T1 = match(Y, rnd, {a: b for a, b in T.items() if a in Y and b in Y}); S = closure(Y, T1, [p]); X = {x for x in B if sum(x) == s+1 and x[i] > c[i] and x[j] > c[j]}
                    one = 'one cell left' if len(C)-n == 1 else 'more left'; st['no flip', 'Case I' if S == X else 'Case II', 'D_i, D_j', tuple(sorted((D[i], D[j]))), one, 'link', linked(R, T, c, i, j, rnd)] += 1
        dirs = [m for m in range(3) if has(R, T, [(c0, add(c0, E[m]))], rnd)]; R -= {c0, add(c0, E[rnd.choice(dirs)])}; T = match(R, rnd, {a: b for a, b in T.items() if a in R and b in R})
print((L, M, N), *(f'\n   {a}: {b}' for a, b in sorted(st.items(), key=str)), flush=True)
