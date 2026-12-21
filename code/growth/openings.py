"""Exits of the sealed sets (notes/GROWTH.md, section 4).

At every window tested this asserts the exit identity, the statement on free sites and, for each clean
opening found, that no sealed set loses a site and one grows or the search succeeds.
Prints the share of stuck windows with a clean opening, and of stuck classes with one in some member.

usage: python -B openings.py AxB workers [window stride] [class stride]
"""
import sys, time
from collections import Counter
from itertools import product
from multiprocessing import Pool
from classes import Classes, classes
from rule import orbits, size
from window import Base

B = K = None


def cover_any(m):
    """Sites covered by a set of edges that need not be a matching."""
    c = 0
    while m:
        k = m & -m
        c |= B.cov[k.bit_length()-1]
        m ^= k
    return c


def exit_check(B, t):
    """The two-slab identities and the exit inequality at a stuck window. Returns inner exits."""
    M, I, O, J, P = t
    AL, AU = B.avail(M, I), B.avail(M, J)
    _, X = B.reach(M, AL & AU)
    cb = size(M & B.black)
    f = [0]*4
    inner = []
    for z, E in enumerate((O, I, J, P)):
        for k, c in enumerate(B.cov):
            if E >> k & 1 and size(c & X) == 1:
                assert not c & X & B.black
                f[z] += 1
                if z in (1, 2):
                    assert not (AU if z == 1 else AL) >> k & 1
                    inner.append((z, k))
    H0 = (M | B.cover(I)) & ~B.cover(O)
    H3 = (M | B.cover(J)) & ~B.cover(P)
    s = lambda H: size(H & X & B.black)-size(H & X & ~B.black)
    assert cb-s(H0) == f[1]-f[0] and cb-s(H3) == f[2]-f[3]
    half = size(O)+size(P)-size(I)-size(J)
    out = sum(size(H & B.black & ~X)+size(H & X & ~B.black) for H in (H0, H3))
    assert f[1]+f[2]-f[0]-f[3] == half+out >= half >= 1
    return inner


def openings(M, I, O, J, P, X, joint):
    """Exits of floor I (the slab (I, O)); returns (kind, new J, new P)."""
    jw = B.full & ~(M | B.cover(J))
    free = lambda s: not joint >> s & 1
    par = {}
    for E, k in ((J, 0), (P, 1)):
        for i, (x, y) in enumerate(B.edges):
            if E >> i & 1:
                par[k, x], par[k, y] = y, x
    e = B.eid
    bit = lambda x, y: 1 << e[x, y]
    for i, (x, y) in enumerate(B.edges):
        if not I >> i & 1 or not (X >> x ^ X >> y) & 1:
            continue
        w, q = (x, y) if X >> x & 1 else (y, x)
        p, r = par.get((0, w)), par.get((0, q))
        assert free(w) and free(q) and (p is None or free(p) and not X >> p & 1) and (r is None or free(r))
        J1, P1 = J, P
        for u, v in ((w, p), (q, r)):
            if v is not None and par.get((1, u)) == v:
                J1 ^= bit(u, v)
                P1 ^= bit(u, v)
        both = lambda s, t: t is None or par.get((1, s)) == t
        if both(w, p) and both(q, r):
            yield 'doubles', J1, P1
        if p is not None and r is not None and (p, r) in e:
            yield 'parallel flip', J ^ bit(w, p) ^ bit(q, r) ^ bit(w, q) ^ bit(p, r), P
        for u, v, t in ((w, q, p), (q, w, r)):            # v a jewel, u covered with partner t
            if t is None or not jw >> v & 1:
                continue
            for g, _ in B.nb[t]:
                if g != u and (g, v) in e:                # square u, v, g, t
                    if par.get((1, t)) == g:
                        yield 'trit onto exit', J ^ bit(u, t) ^ bit(u, v), P ^ bit(t, g) ^ bit(v, g)
                    if jw >> g & 1 and free(g):
                        yield 'double then flip', J ^ bit(u, t) ^ bit(u, v) ^ bit(g, t), P | bit(v, g)
            s = par.get((1, u))                            # u becomes a jewel, jewel at g is spent
            if s is not None and s != t:
                for g, _ in B.nb[t]:
                    if g != u and (g, s) in e and jw >> g & 1 and free(g):
                        yield 'trit to jewel', J ^ bit(u, t) ^ bit(g, t), P ^ bit(u, s) ^ bit(g, s)


def clean(t):
    M, I, O, J, P = t
    A = B.avail(M, I) & B.avail(M, J)
    joint = cover_any(A)
    got = set()
    old = [B.reach(M, A, c)[1] for c in (0, 1)]
    for X in old:
        for S in ((I, O, J, P, 0), (J, P, I, O, 1)):
            for kind, J1, P1 in openings(M, *S[:4], X, joint):
                A1 = B.avail(M, S[0]) & B.avail(M, J1)
                new = [B.reach(M, A1, c) for c in (0, 1)]
                assert any(n[0] for n in new) or (all(n[1] & o == o for n, o in zip(new, old)) and
                                                  any(n[1] != o for n, o in zip(new, old)))
                assert size(P1)-size(J1) == size(S[3])-size(S[2]) or kind in ('doubles', 'double then flip')
                got.add(kind)
    return got


def start(a, b):
    global B
    B = Base(a, b)


def stuck_all(B, M):
    slabs = {}
    for I in B.matchings(B.full & ~M):
        for O in B.matchings(M | B.cover(I)):
            slabs.setdefault(I, []).append((size(O)-size(I), O))
    for I in slabs:
        for J in slabs:
            if J < I or B.reach(M, B.avail(M, I) & B.avail(M, J))[0]:
                continue
            for d, O in slabs[I]:
                for d2, P in slabs[J]:
                    if d+d2 > 0 and (I < J or O <= P):
                        yield (1 if (I, O) == (J, P) else 2), (M, I, O, J, P)


def start2(a, b):
    global K
    start(a, b)
    K = Classes(a, b)


def job(args):
    M, w, i, n, s1, s2 = args
    st = Counter()
    for j, (x, t) in enumerate(stuck_all(B, M)):
        if j % (n*s1) == i*s1:
            exit_check(B, t)
            st['windows'] += w*x
            st['windows with an opening'] += w*x*bool(clean(t))
    for j, (x, c) in enumerate(classes(K, M)):
        if j % (n*s2) == i*s2:
            st['classes'] += w*x
            st['classes with an opening'] += w*x*any(clean((M,)+m) for m in product(*(K.cls(e) for e in c[1:])))
    K.trim()
    return st


if __name__ == '__main__':
    t0 = time.time()
    a, b = map(int, sys.argv[1].split('x'))
    s1, s2 = (int(sys.argv[i]) if len(sys.argv) > i else 1 for i in (3, 4))
    st = Counter()
    jobs = [(M, w, j, 4, s1, s2) for M, w in sorted(orbits(Base(a, b)), key=lambda x: size(x[0])) for j in range(4)]
    with Pool(int(sys.argv[2]), start2, (a, b)) as pool:
        for s in pool.imap_unordered(job, jobs):
            st.update(s)
    print(sys.argv[1], 'strides', s1, s2, dict(st), 'seconds', round(time.time()-t0, 1), flush=True)
