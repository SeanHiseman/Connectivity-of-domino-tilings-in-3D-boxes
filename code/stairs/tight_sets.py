# Regions from a full box (slab.py).  First cell c, direction d = c+e_i possible, the pair (i, j) sealed: no tiling with c-d, g-p.
# If g-h is impossible too (with c-d), print the tight set S = closure of {p, h}: blacks of S by level, coordinates (i, j, k) relative to c.
# usage: python tight_sets.py order L M N seconds seed show
import sys, random, time
from collections import Counter
from stairs import E, D6, add, box, match, has
from order import ORDERS, linked
def reach(Y, T, starts):
    """blacks that can be reached from the white cells `starts`: if a start is to be used otherwise, its partner needs a new white cell, and so on"""
    seen = set(starts); todo = list(starts)
    for w in todo:
        for e in D6:
            x = add(w, e)
            if x in Y and T[x] not in seen: seen.add(T[x]); todo.append(T[x])
    return seen
def closure(Y, T, starts):
    """smallest set S of blacks with T(start) in S and T(N(S)) in S"""
    S = {T[w] for w in starts}; todo = list(S)
    for x in todo:
        for e in D6:
            w = add(x, e)
            if w in Y and T[w] not in S: S.add(T[w]); todo.append(T[w])
    return S
if __name__ == '__main__':
    name = sys.argv[1]; L, M, N, sec, seed, show = map(int, sys.argv[2:8]); B = box(L, M, N); rnd = random.Random(seed); t0 = time.time(); st = Counter(); key = ORDERS[name]; keys = set()
    while time.time()-t0 < sec:
        R = set(B); T = match(R, rnd)
        for c in sorted(B, key=lambda x: (sum(x), key(x))):
            if c not in R: continue
            dirs = [m for m in range(3) if has(R, T, [(c, add(c, E[m]))], rnd)]
            for i in dirs:
                d = add(c, E[i]); Y = R-{c, d}; T1 = match(Y, rnd, {a: b for a, b in T.items() if a in Y and b in Y})
                for j in range(3):
                    g = add(c, E[j]); k = 3-i-j
                    if j == i or g not in Y: continue
                    p, h, f = add(d, E[j]), add(g, E[k]), add(c, E[k])
                    S = closure(Y, T1, [p])
                    if g in S: continue
                    Tg = 'T2 exists' if j in dirs else 'T2 impossible'
                    if h not in Y: st['sealed', Tg, 'h outside'] += 1; continue
                    S2 = closure(Y, T1, [p, h]); st['sealed', Tg, 'g-h possible' if g in S2 else 'g-h IMPOSSIBLE'] += 1
                    if g not in S2:
                        rel = lambda S: {t: sorted(tuple(x[m]-c[m] for m in (i, j, k)) for x in S if sum(x)-sum(c) == t) for t in sorted({sum(x)-sum(c) for x in S})}; D = [(L, M, N)[m]-1-c[m] for m in (i, j, k)]; q = str((D, rel(S2)))
                        if q not in keys and st['shown'] < show and (Tg == 'T2 exists' or '-all' in sys.argv): keys.add(q); st['shown'] += 1; print(Tg, 'pair', (i+1, j+1), 'link', linked(R, T, c, i, j, rnd), 'dirs', [m+1 for m in dirs], 'D', D, 'low', [-c[m] for m in (i, j, k)], 'f', 'in R' if f in R else 'not in R', 'blacks', rel(S2), '| level 0 left', rel([x for x in R if sum(x) == sum(c)]), '| level 1 left', rel([x for x in R if sum(x) == sum(c)+1]), flush=True)
            m = rnd.choice(dirs); R -= {c, add(c, E[m])}; T = match(R, rnd, {a: b for a, b in T.items() if a in R and b in R})
    print(name, (L, M, N), *(f'\n   {a}: {b}' for a, b in sorted(st.items(), key=str)), flush=True)
