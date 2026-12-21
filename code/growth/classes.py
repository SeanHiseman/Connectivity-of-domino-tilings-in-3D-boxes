"""Planar classes of windows.

A class is (M, i, o, j, p): the crossings and, for each floor, the least member of the flip component
of its planar matching. phi is the maximum of |Xb| + |Xw| over the class, or 10**6 if some member has
an alternating cancellation. Xb and Xw are the sites reached by the cancellation search from all
black and from all white crossings.
"""
from window import Base
from rule import size


class Classes:
    def __init__(self, a, b):
        self.B = Base(a, b)
        self.cl, self.sl, self.hp, self.ph = {}, {}, {}, {}

    def cls(self, E):
        """Sorted flip component of a planar matching."""
        c = self.cl.get(E)
        if c is None:
            seen = {E}
            todo = [E]
            for x in todo:
                for u, v in self.B.flips:
                    for y, z in ((u, v), (v, u)):
                        if x & y == y and x ^ y ^ z not in seen:
                            seen.add(x ^ y ^ z)
                            todo.append(x ^ y ^ z)
            c = tuple(sorted(seen))
            for x in c:
                self.cl[x] = c
        return c

    def rep(self, E):
        return self.cls(E)[0]

    def canon(self, t):
        return (t[0],)+tuple(map(self.rep, t[1:]))

    def slab(self, M, i, o):
        """Classes of slabs one non-planar slab move away."""
        k = (M, i, o)
        r = self.sl.get(k)
        if r is None:
            r = set()
            jw = self.B.full & ~(M | self.B.cover(i))
            B = self.B
            for I in self.cls(i):
                for O in self.cls(o):
                    d = I & O
                    while d:
                        e = d & -d
                        d ^= e
                        r.add((self.rep(I ^ e), self.rep(O ^ e)))
                    for q, t, a, a2, b, b2 in B.diag:
                        if jw & q and O & a and I & b:
                            r.add((self.rep(I ^ b ^ b2), self.rep(O ^ a ^ a2)))
            d = B.inside(jw)
            while d:
                e = d & -d
                d ^= e
                r.add((self.rep(i | e), self.rep(o | e)))
            r = self.sl[k] = tuple(r)
        return r

    def hops(self, M, i, j):
        k = (M, i, j)
        r = self.hp.get(k)
        if r is None:
            r = set()
            for I in self.cls(i):
                for J in self.cls(j):
                    for m, x, y in self.B.hops(M, I, J):
                        r.add((m, self.rep(x), self.rep(y)))
            r = self.hp[k] = tuple(r)
        return r

    def phi(self, M, i, j):
        k = (M, i, j)
        f = self.ph.get(k)
        if f is None:
            f = 0
            B = self.B
            for I in self.cls(i):
                for J in self.cls(j):
                    A = B.avail(M, I) & B.avail(M, J)
                    ok, X = B.reach.__wrapped__(B, M, A)
                    if ok:
                        f = 10**6
                        break
                    v = size(X)+size(B.reach.__wrapped__(B, M, A, 1)[1])
                    f = max(f, v)
                if f == 10**6:
                    break
            self.ph[k] = f
        return f

    def next(self, c):
        M, i, o, j, p = c
        for x, y in self.slab(M, i, o): yield M, x, y, j, p
        for x, y in self.slab(M, j, p): yield M, i, o, x, y
        for m, x, y in self.hops(M, i, j): yield m, x, o, y, p

    def trim(self):
        if len(self.cl)+len(self.sl)+len(self.hp)+len(self.ph) > 900000:
            self.cl, self.sl, self.hp, self.ph = {}, {}, {}, {}


def classes(K, M):
    """Positive stuck classes over M, one per floor reversal, with weights in classes."""
    B = K.B
    slabs = {}
    for I in B.matchings(B.full & ~M):
        if K.rep(I) == I:
            for O in B.matchings(M | B.cover(I)):
                if K.rep(O) == O:
                    slabs.setdefault(I, []).append((size(O)-size(I), O))
    top = {i: max(d for d, _ in v) for i, v in slabs.items()}
    for i in slabs:
        for j in slabs:
            if j < i or top[i]+top[j] <= 0 or K.phi(M, i, j) == 10**6:
                continue
            for d, o in slabs[i]:
                for d2, p in slabs[j]:
                    if d+d2 > 0 and (i < j or o <= p):
                        yield (1 if (i, o) == (j, p) else 2), (M, i, o, j, p)
