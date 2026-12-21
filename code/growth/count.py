"""Exact counts of positive windows by type. usage: python -B count.py AxB...
The factorization (M, I, J) x (O, P) makes this fast: 3x4 takes a second, 4x4 about a minute."""
import sys, time
from collections import Counter
from window import Base, apply


def run(a, b):
    t0 = time.time()
    B = Base(a, b)
    size = int.bit_count
    st = Counter()
    # polynomials: number of O of each size inside a region, and those disjoint from I
    poly = {}
    def pol(R, I, clean):
        key = (R, I if clean else 0)
        if key not in poly:
            c = Counter(size(O) for O in B.matchings(R) if not (clean and O & I))
            poly[key] = c
        return poly[key]
    syms = B.symmetries()
    def pairs(p, q, need):
        return sum(x*y for i, x in p.items() for j, y in q.items() if i+j > need)
    for M in range(1 << B.s):
        if size(M) < 2:
            continue
        orb = {apply(s, M) for s, _ in syms}
        if M != min(orb):
            continue
        w = len(orb)
        Is = B.matchings(B.full & ~M)
        adjacent = bool(B.inside(M))
        # group I by (cover, size) for plain counts
        P = Counter()
        for I in Is:
            for i, x in pol(M | B.cover(I), I, False).items():
                P[i-size(I)] += x
        pos = sum(x*y for i, x in P.items() for j, y in P.items() if i+j > 0)
        st['positive'] += w*pos
        if adjacent:
            st['adjacent'] += w*pos
            continue
        Q = Counter()
        info = {}
        for I in Is:
            c = Counter()
            for i, x in pol(M | B.cover(I), I, True).items():
                c[i-size(I)] += x
            info[I] = c
            Q.update(c)
        clean = sum(x*y for i, x in Q.items() for j, y in Q.items() if i+j > 0)
        st['double'] += w*(pos-clean)
        # group by availability mask
        G = {}
        for I in Is:
            G.setdefault(B.avail(M, I), Counter()).update(info[I])
        for A, x in G.items():
            for A2, y in G.items():
                n = pairs(x, y, 0)
                if n and not B.reach(M, A & A2)[0]:
                    st['stuck'] += w*n
    st['longer'] = st['positive']-st['adjacent']-st['double']-st['stuck']
    print(a, b, dict(st), round(time.time()-t0, 1), flush=True)


if __name__ == '__main__':
    for arg in sys.argv[1:]:
        run(*map(int, arg.split('x')))
