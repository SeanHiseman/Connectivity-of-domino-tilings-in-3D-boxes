"""Four-floor windows as five edge sets of the base. Standard library only.

A slab is a pair of floors 0-1 or 2-3. It is given by (M, I, O): the crossings M (sites), the
horizontal dominoes I of the inner floor and O of the exterior floor (matchings, as bit masks of base
edges). I avoids M and O lies over cov(I) | M. The other sites of cov(I) | M are the holes, and the
sites outside cov(I) | M are the jewels.
A window is (M, I, O, J, P) with (I, O) for floors 1, 0 and (J, P) for floors 2, 3, and
    e/2 = |O| + |P| - |I| - |J|.
An edge is available in a slab iff it lies in the inner matching or joins two jewels.
"""
from functools import lru_cache


class Base:
    def __init__(self, a, b):
        self.a, self.b, self.s = a, b, a*b
        self.full = (1 << self.s)-1
        self.edges = []
        for y in range(b):
            for x in range(a):
                p = x+a*y
                if x+1 < a:
                    self.edges.append((p, p+1))
                if y+1 < b:
                    self.edges.append((p, p+a))
        self.eid = {}
        for k, (p, q) in enumerate(self.edges):
            self.eid[p, q] = self.eid[q, p] = k
        self.cov = [1 << p | 1 << q for p, q in self.edges]
        self.black = sum(1 << p for p in range(self.s) if (p % a+p//a) % 2 == 0)
        self.nb = [[] for _ in range(self.s)]
        for k, (p, q) in enumerate(self.edges):
            self.nb[p].append((q, k))
            self.nb[q].append((p, k))
        self.adj = [sum(1 << q for q, _ in v) for v in self.nb]
        # squares as cyclic site lists, with their two parallel edge pairs
        self.sq = []
        for y in range(b-1):
            for x in range(a-1):
                p = x+a*y
                self.sq.append((p, p+1, p+1+a, p+a))
        self.flips = []
        for p, q, r, t in self.sq:
            e = self.eid
            self.flips.append((1 << e[p, q] | 1 << e[r, t], 1 << e[q, r] | 1 << e[t, p]))
        # trits/hops: (q, s, r, p): diagonal q-s and the other two corners r, p in both orders
        self.diag = []
        for c in self.sq:
            for i in range(4):
                q, r, t, p = c[i], c[(i+1) % 4], c[(i+2) % 4], c[(i+3) % 4]
                e = self.eid
                for r1, p1 in ((r, p), (p, r)):
                    # vertical at q, first set has t-r1, second has t-p1  ->
                    # vertical at t, first set has q-r1, second has q-p1
                    self.diag.append((1 << q, 1 << t, 1 << e[t, r1], 1 << e[q, r1],
                                      1 << e[t, p1], 1 << e[q, p1]))

    @lru_cache(None)
    def cover(self, m):
        c = 0
        while m:
            k = m & -m
            c |= self.cov[k.bit_length()-1]
            m ^= k
        return c

    @lru_cache(None)
    def matchings(self, region):
        """All matchings inside a set of sites, as (edge mask)."""
        if not region:
            return (0,)
        p = region & -region
        rest = region ^ p
        out = list(self.matchings(rest))
        for q, k in self.nb[p.bit_length()-1]:
            if rest >> q & 1:
                out.extend(m | 1 << k for m in self.matchings(rest ^ 1 << q))
        return tuple(out)

    @lru_cache(None)
    def inside(self, region):
        """Edges with both ends in region."""
        return sum(1 << k for k, c in enumerate(self.cov) if c & region == c)

    @lru_cache(None)
    def avail(self, M, I):
        return I | self.inside(self.full & ~(M | self.cover(I)))

    def independent(self):
        return [M for M in range(1 << self.s) if not self.inside(M)]

    @lru_cache(None)
    def reach(self, M, A, colour=0):
        """Joint search from every crossing of the colour. Returns (success, reached set)."""
        mine = self.black if colour == 0 else self.full & ~self.black
        X = M & mine
        todo = X
        other = M & ~mine
        while todo:
            p = todo & -todo
            todo ^= p
            i = p.bit_length()-1
            if p & mine:
                new = self.adj[i] & ~X
                if new & other:
                    return True, X | new
            else:
                new = 0
                for q, k in self.nb[i]:
                    if A >> k & 1:
                        new |= 1 << q
                new &= ~X
            X |= new
            todo |= new
        return False, X

    def slab_moves(self, M, I, O):
        """Neighbours of a slab with fixed crossings and holes: (kind, I, O)."""
        out = []
        for u, v in self.flips:
            for x, y in ((u, v), (v, u)):
                if I & x == x:
                    out.append(('fi', I ^ x ^ y, O))
                if O & x == x:
                    out.append(('fo', I, O ^ x ^ y))
        d = I & O
        while d:
            k = d & -d
            d ^= k
            out.append(('d-', I ^ k, O ^ k))
        jw = self.full & ~(M | self.cover(I))
        d = self.inside(jw)
        while d:
            k = d & -d
            d ^= k
            out.append(('d+', I | k, O | k))
        for q, t, r, r2, p, p2 in self.diag:
            if jw & q and O & r and I & p:
                out.append(('t', I ^ p ^ p2, O ^ r ^ r2))
        return out

    def hops(self, M, I, J):
        out = []
        for q, t, r, r2, p, p2 in self.diag:
            if M & q and I & r and J & p:
                out.append((M ^ q ^ t, I ^ r ^ r2, J ^ p ^ p2))
        return out

    def symmetries(self):
        """Site permutations of the rectangle with their edge permutations."""
        a, b = self.a, self.b
        out = []
        for swap in ((0, 1) if a == b else (0,)):
            for fx in (0, 1):
                for fy in (0, 1):
                    def f(p):
                        x, y = p % a, p//a
                        if fx:
                            x = a-1-x
                        if fy:
                            y = b-1-y
                        if swap:
                            x, y = y, x
                        return x+a*y
                    sp = [f(p) for p in range(self.s)]
                    ep = [self.eid[sp[p], sp[q]] for p, q in self.edges]
                    out.append((sp, ep))
        return out


def apply(perm, m):
    out = 0
    while m:
        k = m & -m
        out |= 1 << perm[k.bit_length()-1]
        m ^= k
    return out
