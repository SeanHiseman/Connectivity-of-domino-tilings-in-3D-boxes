"""Hole-free windows with D = 2 in which no walk of n moves that keep D reaches a cancellation or
raises (|Xb| + |Xw|, jewels). See notes/GROWTH.md, section 5, for the construction and the argument.

Checks: the window is a tiling without holes, e/2 = 2, the search fails and each sealed set is a
crossing with its neighbours, none of them a jewel; no move lies in the square of radius R about a crossing; and in every
box of n+1 by n+1 sites all dominoes crossing a line between rows or columns point the same way from
their even to their odd cell.

usage: python -B frozen.py R k n        with k >= 2R+1 the side of the squares, n < R
"""
import sys
from window import Base
from rule import size


def build(R, k, gap):
    a, b = 2*k+2*gap+1, 2*k+2*gap
    lo, hi = (-a-k-1, -b-k-1), (k+1, k+1)
    half = lambda p: (-a-p[0], -b-p[1])
    arrows = [[], []]
    def trace(z, path):
        arrows[z] += zip(path, path[1:])
    main = [(0, -i) for i in range(b+1)]+[(-i, -b) for i in range(1, a+1)]
    trace(0, main)
    trace(1, [half(p) for p in main])
    for z in (0, 1):
        corners = [(1, 0, 1, -1), (0, 1, 1, 1)]
        corners += [(-1, -1, -1, -1), (-1, 0, -1, 1)] if z == 0 else [(0, -1, -1, -1), (-1, 1, -1, 1)]
        for x, y, dx, dy in corners:
            for i in range(R):
                j = k-1-i
                assert j > i
                ring = ([(i, t) for t in range(i, j)]+[(t, j) for t in range(i, j)]
                        + [(j, t) for t in range(j, i, -1)]+[(t, i) for t in range(j, i-1, -1)])
                path = [(x+dx*u, y+dy*v) for u, v in ring]
                trace(z, path)
                trace(1-z, [half(p) for p in path])
    W, H = hi[0]-lo[0]+1, hi[1]-lo[1]+1
    B = Base(W, H)
    s = lambda p: p[0]-lo[0]+W*(p[1]-lo[1])
    E = [0]*4
    hor = []
    for z in (0, 1):
        for p, q in arrows[z]:
            f = 2*z+sum(p) % 2
            assert not E[f] >> B.eid[s(p), s(q)] & 1
            E[f] |= 1 << B.eid[s(p), s(q)]
            tail = p if (sum(p)+f) % 2 == 0 else q
            head = q if tail == p else p
            assert (tail, head) == (p, q)          # the arrows of the drawing are the even-to-odd ones
            hor.append(((tail[0]-lo[0], tail[1]-lo[1]), (head[0]-lo[0], head[1]-lo[1])))
    p, q = s((0, 0)), s((-a, -b))
    return B, (1 << p | 1 << q, E[1], E[0], E[2], E[3]), p, q, hor


def check(R, k, n):
    B, t, p, q, hor = build(R, k, n+2)
    M, I, O, J, P = t
    for E in (I, O, J, P):
        c = 0
        for i, v in enumerate(B.cov):
            if E >> i & 1:
                assert not c & v
                c |= v
    assert not M & (B.cover(I) | B.cover(J)) and B.cover(O) == M | B.cover(I) and B.cover(P) == M | B.cover(J)
    assert size(O)+size(P)-size(I)-size(J) == 2 and not I & O and not J & P
    A = B.avail(M, I) & B.avail(M, J)
    (ok, X), (ok2, Y) = B.reach(M, A), B.reach(M, A, 1)
    assert not ok and not ok2 and {X, Y} == {1 << v | B.adj[v] for v in (p, q)}
    assert not (B.adj[p] | B.adj[q]) & ~(B.cover(I) & B.cover(J))      # no neighbour of p or q is a jewel
    ends = lambda m: [x for i, e in enumerate(B.edges) if m >> i & 1 for x in e]
    near = lambda v, ss: all(max(abs(u % B.a-v % B.a), abs(u//B.a-v//B.a)) <= R for u in ss)
    moved = 0
    for I0, O0 in ((I, O), (J, P)):
        for _, x, y in B.slab_moves(M, I0, O0):
            ss = set(ends((x ^ I0) | (y ^ O0)))
            moved += 1
            assert not near(p, ss) and not near(q, ss)
    for m, x, y in B.hops(M, I, J):
        ss = set(ends((x ^ I) | (y ^ J))+[i for i in range(B.s) if (m ^ M) >> i & 1])
        assert not near(p, ss) and not near(q, ss)
    # 3. crossings of a cut: (column, row, sign) for x-dominoes, likewise for y-dominoes
    cx, cy = {}, {}
    for (x, y), (u, v) in hor:
        if y == v:
            cx.setdefault(min(x, u), []).append((y, u-x))
        else:
            cy.setdefault(min(y, v), []).append((x, v-y))
    for cut in (cx, cy):
        for c, items in cut.items():
            items.sort()
            for i, (y, s) in enumerate(items):
                for y2, s2 in items[i+1:]:
                    if y2-y > n:
                        break
                    assert s2 == s, ('opposite signs on a cut', c, y, y2)
    print(f'R {R} k {k}: {B.a}x{B.b}x4, innermost side {k-2*(R-1)}, other moves {moved}, cut condition holds at n = {n}',
          f'=> no growth of (|Xb|+|Xw|, jewels) in {min(R-1, n)} moves', flush=True)


if __name__ == '__main__':
    check(*map(int, sys.argv[1:4]))
