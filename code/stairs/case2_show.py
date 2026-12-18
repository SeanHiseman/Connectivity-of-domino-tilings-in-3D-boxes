# Prints sealed pairs of Case II where link (d) is not available: forced dominoes (same in all tilings of R) and the free part, relative to c in order (i, j, k).
# usage: python case2_show.py L M N seconds seed show
import sys, random, time
from stairs import E, D6, add, box, match, has
from order import linked
from tight_sets import closure
L, M, N, sec, seed, show = map(int, sys.argv[1:7]); B = box(L, M, N); rnd = random.Random(seed); t0 = time.time(); far = (L-1, M-1, N-1); n = tot = 0; seen = set()
while time.time()-t0 < sec and n < show:
    T0 = match(B, rnd); s = rnd.randrange(1, sum(far)-1); R = {x for x in B if sum(x) >= s and sum(T0[x]) >= s}; T = {a: b for a, b in T0.items() if a in R}; C = [x for x in R if sum(x) == s]; rnd.shuffle(C)
    for q in range(len(C)):
        for c in C[q:]:
            dirs = [m for m in range(3) if has(R, T, [(c, add(c, E[m]))], rnd)]
            for i, j in ((0, 1), (0, 2), (1, 2)):
                if i not in dirs or j not in dirs: continue
                d, g = add(c, E[i]), add(c, E[j]); p = add(d, E[j]); k = 3-i-j
                if has(R, T, [(c, d), (g, p)], rnd): continue
                Y = R-{c, d}; T1 = match(Y, rnd, {a: b for a, b in T.items() if a in Y and b in Y}); S = closure(Y, T1, [p]); X = {x for x in B if sum(x) == s+1 and x[i] > c[i] and x[j] > c[j]}; l = linked(R, T, c, i, j, rnd)
                if S == X or l == 'd': continue
                tot += 1; rel = lambda x: tuple(x[m]-c[m] for m in (i, j, k)); options = {x: [w for w in (add(x, e) for e in D6) if w in R and has(R, T, [(x, w)], rnd)] for x in R}
                key = (tuple(sorted(map(rel, R))), i, j)
                if key in seen or n >= show: continue
                seen.add(key); n += 1
                print(f'\nbox {(L, M, N)} c {c} pair {(i+1, j+1)} link {l} directions', [rel(add(c, E[m])) for m in dirs], 'D', rel(far), 'low', rel((0, 0, 0)))
                print('  blacks S of the sealed set:', {t: sorted(rel(x) for x in S if sum(x)-s == t) for t in sorted({sum(x)-s for x in S})})
                print('  forced:', sorted((rel(x), rel(o[0])) for x, o in options.items() if len(o) == 1 and x < o[0]))
                print('  free cells:', {rel(x): [rel(w) for w in o] for x, o in sorted(options.items(), key=lambda t: (sum(t[0]), t[0])) if len(o) > 1 and (sum(x)-s) % 2 == 1}, flush=True)
        c = C[q]; dirs = [m for m in range(3) if has(R, T, [(c, add(c, E[m]))], rnd)]; R -= {c, add(c, E[rnd.choice(dirs)])}; T = match(R, rnd, {a: b for a, b in T.items() if a in R and b in R})
print('cases', tot)
