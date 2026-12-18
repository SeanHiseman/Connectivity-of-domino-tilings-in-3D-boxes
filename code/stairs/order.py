# One-cell-at-a-time peeling.  W a filter with lowest level C.  Peel the cells of C in a fixed order; the partners of the earlier cells are holes, the later
# cells stay free.  For the next cell c: the directions that extend to a tiling of the remaining region R must be joined by single moves at c, which are
# (a) flip c-d, g-p;  (b) trit c-d, g-h, b-r;  (d) trit c-d, u-l, v-g.  These are all moves that change the partner of c.  If this holds for every W and
# every choice of the earlier partners, then Claim F follows by induction on the number of cells.
# usage: python order.py all L M N | python order.py random L M N seconds seed
import sys, random, time
from collections import Counter
from stairs import E, D6, add, box, match, has, random_filter
from local_lemma import partitions
ORDERS = {'x': lambda c: (c[0], c[1]), 'x,-y': lambda c: (c[0], -c[1]), '-x': lambda c: (-c[0], c[1]), '-x,-y': lambda c: (-c[0], -c[1])}
def linked(R, T, c, i, j, rnd):
    k = 3-i-j; d, g = add(c, E[i]), add(c, E[j]); p, b, h = add(d, E[j]), add(d, E[k]), add(g, E[k]); r = add(p, E[k]); l = add(p, D6[3+k]); u, v = add(l, D6[3+j]), add(l, D6[3+i])
    return next((name for name, pairs in (('a', [(c, d), (g, p)]), ('b', [(c, d), (g, h), (b, r)]), ('d', [(c, d), (u, l), (v, g)])) if has(R, T, pairs, rnd)), None)
def test(R, T, c, rnd, st):
    """True if the directions of c in R are joined by single moves"""
    dirs = [m for m in range(3) if has(R, T, [(c, add(c, E[m]))], rnd)]; st['directions', len(dirs)] += 1
    if len(dirs) < 2: return dirs, True
    comp = {m: m for m in dirs}
    for i, j in ((0, 1), (0, 2), (1, 2)):
        if i in comp and j in comp:
            if linked(R, T, c, i, j, rnd): a, b = comp[i], comp[j]; comp = {m: a if v == b else v for m, v in comp.items()}
    return dirs, len(set(comp.values())) == 1
if __name__ == '__main__':
    mode, L, M, N = sys.argv[1], *map(int, sys.argv[2:5]); B = box(L, M, N); t0 = time.time(); rnd = random.Random(int(sys.argv[6]) if mode == 'random' else 1)
    for name, key in ORDERS.items():
        st = Counter(); t0 = time.time(); shown = 0
        def bad(R, c, dirs):
            global shown
            st['FAIL'] += 1
            if shown < 2 and len(R) < 60: shown += 1; print('  fail', name, 'c', c, 'directions', dirs, 'R', sorted(R, key=lambda x: (sum(x), x)), flush=True)
        if mode == 'all':
            for h in partitions(L, M, N):
                W = {x for x in B if x[2] >= h[x[:2]]}
                if not W or sum((-1)**sum(x) for x in W): continue
                s = min(map(sum, W)); C = sorted((x for x in W if sum(x) == s), key=key); T = match(W, rnd)
                if not T: continue
                todo = [(frozenset(W), T)]; st['filters'] += 1
                for c in C:
                    new = {}
                    for R, T in todo:
                        dirs, ok = test(R, T, c, rnd, st)
                        if not ok: bad(R, c, dirs)
                        for m in dirs:
                            V = R-{c, add(c, E[m])}
                            if V not in new: new[V] = match(V, rnd, {a: b for a, b in T.items() if a in V and b in V})
                    todo = list(new.items())
        else:
            while time.time()-t0 < float(sys.argv[5]):
                W = random_filter(B, rnd); T = match(W, rnd) if W else None
                if not T: continue
                s = min(map(sum, W)); C = sorted((x for x in W if sum(x) == s), key=key); R = set(W)
                for c in C:
                    dirs, ok = test(R, T, c, rnd, st)
                    if not ok: bad(R, c, dirs)
                    m = rnd.choice(dirs); R -= {c, add(c, E[m])}; T = match(R, rnd, {a: b for a, b in T.items() if a in R and b in R})
        print(mode, (L, M, N), 'order', name, {str(a): b for a, b in sorted(st.items(), key=str)}, f'{time.time()-t0:.0f}s', flush=True)
