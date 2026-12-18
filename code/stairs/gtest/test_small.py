"""Validate gall.py against brute force on tiny boxes.

Brute force: list ALL tilings of R (and of R+{r,y}), find all single flips and
trits directly, and compute the components of records.  Compare with gall.
"""
import sys
from itertools import product, combinations
sys.path.insert(0, '.')
from gall import nbrs, lvl, Lower, ordinary, excursion, roof, supports

def tilings(region):
    region = set(region)
    def go(left):
        if not left:
            yield {}
            return
        x = min(left)
        for y in nbrs(x):
            if y in left:
                for T in go(left - {x, y}):
                    T = dict(T); T[x] = y; T[y] = x
                    yield T
    return list(go(frozenset(region)))

def moves_of(T, region):
    out = []
    for x in region:
        for old, new in supports(x, region):
            if all(T[a] == b for a, b in old):
                U = dict(T)
                for a, b in new:
                    U[a] = b; U[b] = a
                out.append(U)
    return out

def brute_components(region, top):
    tl = tilings(region)
    rec = lambda T: tuple(T[c] for c in sorted(top))
    keys = sorted({rec(T) for T in tl})
    idx = {k: i for i, k in enumerate(keys)}
    p = list(range(len(keys)))
    def f(a):
        while p[a] != a:
            a = p[a]
        return a
    for T in tl:
        for U in moves_of(T, region):
            a, b = f(idx[rec(T)]), f(idx[rec(U)])
            p[a] = b
    return keys, [f(i) for i in range(len(keys))]

def check_box(dims, far_t):
    box = set(product(*map(range, dims)))
    nchecked = 0
    for t in far_t:
        L = sorted(x for x in box if lvl(x) == t)
        low = {x for x in box if lvl(x) < t}
        for n in range(len(L)+1):
            for C in combinations(L, n):
                C = set(C)
                R = low | C
                oracle = Lower({x for x in box if lvl(x) <= t+1})
                if oracle.complete(R) is None or Lower(box - R).complete(box - R) is None:
                    continue
                lay, recs, comp = ordinary(box, t, C, oracle)
                keys, bcomp = brute_components(R, C)
                mine = sorted(lay.key(r) for r, w in recs)
                assert mine == keys, ('states differ', dims, t, C)
                # same partition?
                kidx = {k: i for i, k in enumerate(keys)}
                pairs_m = {(comp[i], bcomp[kidx[lay.key(r)]]) for i, (r, w) in enumerate(recs)}
                assert len({a for a, b in pairs_m}) == len({b for a, b in pairs_m}) == len(pairs_m), ('ordinary partition differs', dims, t, C)
                for r in sorted(set(L) - C):
                    for m in range(3):
                        y = tuple(v + (d == m) for d, v in enumerate(r))
                        if y not in box:
                            continue
                        groups, cnt = excursion(box, t, C, r, y, oracle, recs, comp)
                        # brute: records of R+{r,y}
                        keys2, bc2 = brute_components(R | {r, y}, C | {r, y})
                        top2 = sorted(C | {r, y})
                        pos = {c: i for i, c in enumerate(top2)}
                        g = {}
                        for i, (rec, w) in enumerate(recs):
                            ext = dict(rec); ext[r] = y; ext[y] = r
                            k = tuple(ext[c] for c in top2)
                            g.setdefault(bc2[keys2.index(k)], set()).add(comp[i])
                        bgroups = sorted(sorted(s) for s in g.values())
                        assert bgroups == groups, ('excursion differs', dims, t, C, r, y, groups, bgroups)
                        if roof(C, r, y):
                            assert all(len(s) == 1 for s in groups) or len(set(comp)) == 1
                        nchecked += 1
    return nchecked

if __name__ == '__main__':
    total = 0
    for dims, ts in [((2,2,2), range(4)), ((2,2,3), range(5)), ((2,3,3), range(6)), ((2,2,4), range(6))]:
        n = check_box(dims, ts)
        total += n
        print(dims, 'excursion checks agreeing with brute force:', n, flush=True)
    print('total', total)
