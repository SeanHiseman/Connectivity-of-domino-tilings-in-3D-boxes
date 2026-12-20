"""Frozen four-floor windows at the outermost loop vertex (notes/LOOPS.md section 6).

    python frozen_windows.py

Standard library only.  Own parser, move finder and loop tracer.  It checks:
  1. the 7x7x8 tiling END and the 8x8x8 tiling CORNER: no flip in the box, no flip or trit in
     floors 2-5, the outermost loop vertex and the nearest ends of its arcs, no through site,
     and the escape moves at gaps 2 and 6 (one trit, then one flip, E down by two);
  2. the hole-free construction of Proposition 6.2 for r = 1..6: a valid tiling with two middle
     crossings whose outermost loop vertex has no flip or trit in its square of radius r.

Grids: one line per y (the first line has the largest y), one word per floor 0..N-1, one
character per x.  > < n s ^ v point to the partner in directions +x, -x, +y, -y, +z, -z.
"""
import itertools
from itertools import product

END = """
^s^s><^  v^v><^v  ^v><svs  v><><s^  ^s><><v  v^s><><  ^v><><^  v><><sv
snsns><  ^s><><s  v><snsn  ><><sns  sns><s^  ^sn^><v  v><v^><  ><><vns
nsn^n^s  sn^v^vn  ><vnvns  s><snsn  nsn^sns  sn^v^s^  ><v^v^v  s><vsvn
sn^><sn  n^v^s^s  sv^v^vn  nsvnvns  sn^snsn  n^v^sns  sv^v><^  nsvsnsv
n^s^sns  sv^vnsn  nsv><><  sn><><n  n><nsns  ><^snsn  nsv><><  snsnsns
><nsnsn  n><><n^  sn><><v  n><><><  ><><nsn  ^><n^n^  vn><v^v  nsnsnvn
^><n^n^  v^><v^v  nv^><v^  ><v^><v  ^><v^n^  v^><v^v  ^v^><v^  vnvn><v
"""

CORNER = """
><s^><s^  s><vs><v  ^s><><s^  v><><><v  ><><><><  ^><><><s  vs><><s^  s><><><v
s^n><sns  nv><n^><  sns><vns  ^s><><s^  v><><><v  ><><s^sn  sn^><vns  nsvs><><
ns><^nsn  s><^vs^s  nsnv><vn  sns><sns  ^s><><s^  v><snsnv  ns><><sn  snsns><s
sns^><ns  ns^v^nsn  snv^v><s  nsnvsnsn  sns><sns  ^s^n^ns^  vnv^v^nv  nsnvnvsn
nsns^><n  sns^v^ns  n><vsvsn  sn><nsns  nsns^nsn  sn><v^ns  ^><><v><  vn><><ns
snsns^><  nsn><vsn  ><><nsns  n><><nsn  snsn><ns  ns^s^s^n  ><v^v^vs  s><vsvsn
nsnsn><^  ^n><><nv  v><><nsn  ><><><ns  nsn><><n  ^nsnsn><  v><><><n  ns><nsns
^n^n><><  v^v><><^  ^v><><nv  v><><><n  ^n><><><  v^n^n><^  ^v^v><^v  vnv><nvn
"""

D6 = {'>': (1, 0, 0), '<': (-1, 0, 0), 'n': (0, 1, 0), 's': (0, -1, 0), '^': (0, 0, 1), 'v': (0, 0, -1)}


def parse(txt):
    rows = [l.split() for l in txt.strip('\n').splitlines() if l.strip()]
    Y, Z, X = len(rows), len(rows[0]), len(rows[0][0])
    P = {}
    for r, words in enumerate(rows):
        assert len(words) == Z
        for z, w in enumerate(words):
            assert len(w) == X
            for x, ch in enumerate(w):
                d = D6[ch]
                P[(x, Y - 1 - r, z)] = (x + d[0], Y - 1 - r + d[1], z + d[2])
    check(P)
    return P, X, Y, Z


def check(P):
    for c, q in P.items():
        assert q in P and P[q] == c and sum(abs(c[i] - q[i]) for i in range(3)) == 1


def add(*v):
    return tuple(map(sum, zip(*v)))


def flips(P, zlo=0, zhi=10**9):
    """Unit squares whose two opposite sides are dominoes."""
    out = []
    for c in P:
        for e1, e2 in itertools.combinations([(1, 0, 0), (0, 1, 0), (0, 0, 1)], 2):
            sq = [c, add(c, e1), add(c, e1, e2), add(c, e2)]
            if all(q in P and zlo <= q[2] <= zhi for q in sq):
                if (P[sq[0]] == sq[1] and P[sq[3]] == sq[2]) or (P[sq[0]] == sq[3] and P[sq[1]] == sq[2]):
                    out.append(sq)
    return out


def trits(P, zlo=0, zhi=10**9):
    """(gap, cube): three dominoes inside a unit cube covering all but two opposite corners."""
    out = []
    for c in P:
        cube = [add(c, (i, j, k)) for i in (0, 1) for j in (0, 1) for k in (0, 1)]
        if not all(q in P for q in cube) or not (zlo <= c[2] and c[2] + 1 <= zhi):
            continue
        inside = {frozenset((q, P[q])) for q in cube if P[q] in cube}
        if len(inside) != 3:
            continue
        rest = [q for q in cube if q not in set().union(*inside)]
        if len(rest) == 2 and all(rest[0][i] != rest[1][i] for i in range(3)):
            out.append((c[2] + 1, cube))
    return out


def rematch(P, cells):
    """Replace the dominoes on these cells by the other perfect matching of their cycle."""
    cur = {frozenset((c, P[c])) for c in cells}
    adj = lambda a, b: sum(abs(a[i] - b[i]) for i in range(3)) == 1
    for perm in itertools.permutations(cells):
        M = {frozenset(perm[i:i + 2]) for i in range(0, len(perm), 2)}
        if M != cur and all(adj(*tuple(e)) for e in M):
            Q = dict(P)
            for e in M:
                a, b = tuple(e)
                Q[a], Q[b] = b, a
            return Q
    raise AssertionError('no other matching')


def counts(P, Z):
    v = lambda g: [c[:2] for c in P if c[2] == g - 1 and P[c] == (c[0], c[1], g)]
    E = sum(len(v(g)) for g in range(2, Z, 2))
    O = sum(len(v(g)) for g in range(1, Z, 2))
    return E, O, {g: v(g) for g in range(1, Z)}


def slab_curves(P, X, Y, Z):
    """Arcs and through sites of each pair of floors (2j, 2j+1)."""
    pairs = []
    for j in range(Z // 2):
        adj, kind = {}, {}
        for x, y in product(range(X), range(Y)):
            s = (x, y)
            if P[(x, y, 2 * j)] == (x, y, 2 * j + 1):
                continue                                  # jewel
            adj[s] = [P[(x, y, f)][:2] for f in (2 * j, 2 * j + 1) if P[(x, y, f)][2] == f]
            kind[s] = len(adj[s])
        arcs, seen = [], set()
        for s in adj:
            if kind[s] == 1 and s not in seen:
                arc, prev, cur = [s], None, s
                seen.add(s)
                while True:
                    nxt = [t for t in adj[cur] if t != prev]
                    if not nxt:
                        break
                    prev, cur = cur, nxt[0]
                    arc.append(cur)
                    seen.add(cur)
                    if kind[cur] == 1:
                        break
                arcs.append(arc)
        pairs.append({'arcs': arcs, 'through': [s for s in adj if kind[s] == 0],
                      'closed': sum(1 for s in adj if kind[s] == 2 and s not in seen)})
    return pairs


def end_gap(P, s, j):
    x, y = s
    return 2 * j if P[(x, y, 2 * j)] == (x, y, 2 * j - 1) else 2 * j + 2


ESCAPES = {'END': [(2, (2, 2), (1, 1), (1, 0)), (6, (2, 4), (1, 5), (0, 5))],
           'CORNER': [(2, (5, 3), (6, 4), (6, 5)), (6, (5, 6), (4, 5), (4, 4))]}


def counterexample(name, txt):
    P, X, Y, Z = parse(txt)
    E, O, v = counts(P, Z)
    pairs = slab_curves(P, X, Y, Z)
    T = trits(P)
    print(f'{name}: {X}x{Y}x{Z}, verticals at gaps 1..{Z-1}: {[len(v[g]) for g in range(1, Z)]}, (E,-O) = ({E},{-O})')
    print(f'  flips in the box: {len(flips(P))}; trits by gap: {[sum(g == k for g, _ in T) for k in range(1, Z)]}')
    print(f'  arcs per pair {[len(p["arcs"]) for p in pairs]}, through sites {sum(len(p["through"]) for p in pairs)}, '
          f'closed-curve sites {sum(p["closed"] for p in pairs)}')
    assert not flips(P) and not flips(P, 2, 5) and not trits(P, 2, 5)
    assert all(not p['through'] for p in pairs)
    verts = [((3 * s[0] + 2 * s[1], s[0], j), s, j) for j, p in enumerate(pairs) for a in p['arcs'] for s in a]
    tip = max(verts)[1]
    assert tip == (X - 1, Y - 1)
    wD = len(v[4]); wO = len(v[3]) + len(v[5])
    print(f'  outermost vertex {tip}; window floors 2-5: no flip, no trit, (D,-O) = ({wD},{-wO})')
    for _, s, j in sorted(verts, reverse=True):
        if s == tip:
            arc = next(a for a in pairs[j]['arcs'] if s in a)
            i = arc.index(s)
            ends = sorted(((i, arc[0]), (len(arc) - 1 - i, arc[-1])))
            for d, e in ends:
                print(f'    pair {j}: end {e}, distance {d}, crossing at gap {end_gap(P, e, j)}')
            g = end_gap(P, ends[0][1], j)
            assert g == 4 and ends[0][0] < ends[1][0] or ends[0][0] == ends[1][0]
            x, y = ends[0][1]
            assert not (P[(x, y, 2)] == (x, y, 1) or P[(x, y, 5)] == (x, y, 6))   # no hole in its column
    for g, old, new, part in ESCAPES[name]:
        cube = next(c for gg, c in T if gg == g and {old, new} <= {q[:2] for q in c})
        Q = rematch(P, [q for q in cube if P[q] in cube])
        assert Q[(*new, g - 1)] == (*new, g) and Q[(*old, g - 1)] != (*old, g)
        sq = [(*new, g - 1), (*new, g), (*part, g), (*part, g - 1)]
        assert Q[sq[0]] == sq[1] and Q[sq[3]] == sq[2]
        R = rematch(Q, sq)
        check(R)
        E2, O2, _ = counts(R, Z)
        assert (E2, O2) == (E - 2, O)
        print(f'  escape at gap {g}: trit {old} -> {new}, flip with {part}: (E,-O) = ({E2},{-O2})')


def dom(a, b): return (a, b) if a < b else (b, a)
def flat(a, b, z): return dom((*a, z), (*b, z))
def vert(s, z): return ((*s, z), (*s, z + 1))
def shift(d, i, j): return tuple((c[0] + i, c[1] + j, c[2]) for c in d)


def rings(r):
    k = 2*r+1
    a, b = k+2, k+1
    sites = set(product(range(-a, k+1), range(-b, k+1)))
    T = {vert(p, 1) for p in ((0, 0), (-a, -b))}
    for z in (0, 2):
        free = sites.copy()

        def trace(path):
            for p, q in zip(path, path[1:]):
                T.add(flat(p, q, z + sum(p) % 2))
            for p in set(path):
                free.remove(p)

        path = [(0, -i) for i in range(b+1)] + [(-i, -b) for i in range(1, a+1)]
        if z == 2:
            path = [(-a, i) for i in range(-b, 0)] + [(i, 0) for i in range(-a, 1)]
        trace(path)
        corners = [(1, 0, 1, -1), (0, 1, 1, 1)]
        if z == 0:
            corners += [(-1, -1, -1, -1), (-1, 0, -1, 1)]
        else:
            corners += [(0, -1, -1, -1), (-1, 1, -1, 1)]
        for x, y, dx, dy in corners:
            for i in range(r):
                j = k-1-i
                ring = ([(i, t) for t in range(i, j)] + [(t, j) for t in range(i, j)]
                        + [(j, t) for t in range(j, i, -1)] + [(t, i) for t in range(j, i-1, -1)])
                trace([(x+dx*u, y+dy*v) for u, v in ring])
        T.update(vert(p, z) for p in free)
    return {shift(d, a, b) for d in T}, (k+1+a, k+1+b), (a, b)


def rings_check(r):
    T, (X, Y), p = rings(r)
    P = {}
    for a, b in T:
        assert a not in P and b not in P
        P[a], P[b] = b, a
    assert len(P) == 4 * X * Y
    check(P)
    E, O, v = counts(P, 4)
    pairs = slab_curves(P, X, Y, 4)
    assert E == 2 and all(len(q['arcs']) == 1 for q in pairs)
    verts = [((3 * s[0] + 2 * s[1], s[0], j), s, j) for j, q in enumerate(pairs) for a in q['arcs'] for s in a]
    assert max(verts)[1] == p
    inB = lambda cs: all(abs(c[0] - p[0]) <= r and abs(c[1] - p[1]) <= r for c in cs)
    assert p[0] - r >= 0 and p[1] - r >= 0 and p[0] + r < X and p[1] + r < Y
    nf = sum(inB(sq) for sq in flips(P)); nt = sum(inB(c) for _, c in trits(P))
    assert nf == nt == 0
    print(f'r = {r}: {X}x{Y}x4, two middle crossings, outermost vertex {p}, no flip or trit in its square of radius {r}')


if __name__ == '__main__':
    counterexample('END', END)
    counterexample('CORNER', CORNER)
    for r in range(1, 7):
        rings_check(r)
