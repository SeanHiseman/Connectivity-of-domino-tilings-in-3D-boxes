"""Standalone verifier for a counterexample to the weaker hypothesis G.

Python standard library only; imports no project code.  Usage:
    python verify_g.py cert_t23.json
Checks every finite fact used by the proof in SIDE.md:
  1. W tiles the complement of R = (levels < t) + C, the two given tilings
     tile R, and every level <= t lies inside the box (free layer).
  2. C = X + E + Lo with Lo inside the enclosed triangle, apex (a,b,n) in Lo.
  3. Tight count on P = Y + O + Row0 (Lemma 1).
  4. Row h / row n structure (Lemma 2): one landing, two balanced halves,
     strips do not share places below row n, only the apex joins the halves.
  5. Every exterior domino at a missing cell is side-safe, rule (i) or (ii).
  6. The two tilings of R land on opposite halves (exits on opposite strips).
  7. Lemma 3 exhaustively: for Z = R and Z = R + {r, W(r)} for every missing r,
     every flip or trit support through a row-h cell whose two matchings land
     in different halves has an untileable rest, so the move never occurs.
"""
import json
import sys
from itertools import product


def nbrs(x):
    i, j, k = x
    return ((i-1, j, k), (i+1, j, k), (i, j-1, k), (i, j+1, k), (i, j, k-1), (i, j, k+1))


def lvl(x):
    return sum(x)


def e(m):
    return tuple(int(d == m) for d in range(3))


def add(x, y, s=1):
    return tuple(p+s*q for p, q in zip(x, y))


def tiling(dominoes, region):
    mate = {}
    for u, v in dominoes:
        u, v = tuple(u), tuple(v)
        assert sum(abs(p-q) for p, q in zip(u, v)) == 1, 'not a unit edge'
        assert u not in mate and v not in mate, 'overlap'
        mate[u], mate[v] = v, u
    assert set(mate) == region, 'does not cover the region exactly'
    return mate


def perfect(cells):
    """Bipartite perfect matching by augmenting paths (True/False)."""
    mate = {}
    for root in sorted(x for x in cells if sum(x) % 2 == 0):
        parent = {root: None}
        queue = [root]
        found = None
        for u in queue:
            for v in nbrs(u):
                if v not in cells or v in parent:
                    continue
                parent[v] = u
                if v not in mate:
                    found = v
                    break
                parent[mate[v]] = v
                queue.append(mate[v])
            if found:
                break
        if found is None:
            return False
        v = found
        while v is not None:
            u = parent[v]
            nxt = parent[u]
            mate[v], mate[u] = u, v
            v = nxt
    return 2*len([x for x in cells if sum(x) % 2 == 0]) == len(cells) == len(mate)


def cycles(p, Z):
    """Flip and trit supports (alternating 4- and 6-cycles in a unit cube) through p."""
    out = set()
    def extend(path):
        if len(path) in (4, 6) and p in nbrs(path[-1]):
            if len(path) == 4 or all(sum(c)-6*min(c) == 3 for c in zip(*path)):
                out.add(tuple(path))
        if len(path) < 6:
            for y in nbrs(path[-1]):
                if y in Z and y not in path and all(max(c)-min(c) <= 1 for c in zip(*path, y)):
                    extend(path+[y])
    extend([p])
    return out


def main(path):
    d = json.load(open(path))
    t, a, b = d['t'], d['a'], d['b']
    d1, d2, d3 = d['d']
    dims = d['dims']
    box = set(product(*map(range, dims)))
    assert len(box) % 2 == 0
    w, n = a+b, t-a-b
    h = n+1
    assert a >= 1 and b >= 1 and n >= 5 and d3 == t-1 and 0 <= d1 < a <= d2 < t-1-b
    inbox = lambda x: x in box
    free = {(i, j, k) for i in range(t+1) for j in range(t+1) for k in range(t+1) if i+j+k <= t}
    assert free <= box, 'levels <= t must be uncut'
    level = lambda s: {x for x in box if lvl(x) == s}
    Lt = level(t)
    C = {tuple(x) for x in d['C']}
    R = {x for x in box if lvl(x) < t} | C

    # 1. tilings
    W = tiling(d['W'], box-R)
    left = tiling(d['left'], R)
    right = tiling(d['right'], R)
    print('1. W tiles the complement (%d cells); two tilings of R (%d cells): OK' % (len(box-R), len(R)))

    # 2. structure of C
    X = {x for x in Lt if 2 <= x[2] <= h and (x[0] < a or x[1] < b)}
    E = {x for x in Lt if x[2] == 0 and x != (t, 0, 0)} | \
        {x for x in Lt if x[2] == 1 and x[0] not in (d1, d2, d3)}
    Tri = {x for x in Lt if x[0] >= a and x[1] >= b and 2 <= x[2] <= n}
    Lo = C - X - E
    assert X | E <= C and Lo <= Tri, 'C is not X + E + loose cells of the triangle'
    apex = (a, b, n)
    assert apex in Lo, 'apex must be loose'
    print('2. C = X + E + %d loose cells of the triangle, apex %s loose: OK' % (len(Lo), apex))

    # 3. tight count
    L1 = level(t-1)
    Y = {v for v in L1 if 2 <= v[2] <= h and (v[0] < a or v[1] < b)}
    O = {v for v in L1 if v[2] == 1}
    Row0 = {v for v in L1 if v[2] == 0}
    P = Y | O | Row0
    down = lambda x: [y for y in nbrs(x) if y in box and lvl(y) == lvl(x)-1]
    up = lambda x: [y for y in nbrs(x) if y in box and lvl(y) == lvl(x)+1]
    assert all(set(down(x)) <= Y | O for x in X)
    assert all(set(down(x)) <= Row0 | O for x in E)
    S2 = {v for v in level(t-2) if v[2] == 0}
    below = {u for v in S2 for u in down(v)}
    assert len(S2) == t-1 and len(below) == t-2 and all(set(up(v)) <= Row0 | O for v in S2)
    assert all(v[2] == 0 for v in below)
    assert len(P) == len(X)+len(E)+1, (len(P), len(X), len(E))
    print('3. |X|=%d |Y|=%d |E|=%d |P|=%d = |X|+|E|+1; X->Y+O, E->Row0+O, %d cells of level t-2 row 0 see %d below: OK'
          % (len(X), len(Y), len(E), len(P), len(S2), len(below)))

    # 4. top structure
    Xh = {x for x in X if x[2] == h}
    Yh = {v for v in Y if v[2] == h}
    Xn = {x for x in X if x[2] == n}
    Yn = {v for v in Y if v[2] == n}
    assert len(Xh) == w and len(Yh) == w-1 and len(Xn) == w and len(Yn) == w
    # who among X+E can use Yh and Yn
    for v in Yh:
        assert {x for x in up(v) if x in X | E} <= Xh
    for v in Yn:
        assert {x for x in up(v) if x in X | E} <= Xn | Xh
    for x in Xh:
        assert set(down(x)) <= Yh | Yn
    for x in Xn:
        assert set(down(x)) <= Yn | {v for v in Y if v[2] == n-1}
    XnL = {x for x in Xn if x[0] < a}
    XnR = Xn - XnL
    YnL = {v for v in Yn if v[0] < a}
    YnR = Yn - YnL
    assert all(x[1] < b for x in XnR)
    assert all(set(down(x)) & Yn <= YnL for x in XnL) and all(set(down(x)) & Yn <= YnR for x in XnR)
    assert len(XnL) == len(YnL) and len(XnR) == len(YnR)
    # below row n the two strips never share a place of Y + O
    for v in Y | O:
        if v[2] >= n:
            continue
        users = [x for x in up(v) if x in X]
        sides = {x[0] < a for x in users}
        assert len(sides) <= 1, ('strips share a place', v)
    # the only hexagon moving the landing across the halves uses the apex
    cross = []
    for q in level(t+1):
        dn = [add(q, e(m), -1) for m in range(3)]
        if not all(x in box for x in dn):
            continue
        hh = [x for x in dn if x in Xh]
        if len(hh) == 2:
            lands = [add(q, add(e(m1), e(m2)), -1) for m1 in range(3) for m2 in range(m1+1, 3)]
            lands = [v for v in lands if v in Yn]
            if len({v in YnL for v in lands}) == 2:
                cross.append([x for x in dn if x not in Xh][0])
    assert cross == [apex], cross
    print('4. row h: %d cells, %d places; row n halves %d+%d balanced; strips disjoint below n; only the apex joins the halves: OK'
          % (len(Xh), len(Yh), len(XnL), len(XnR)))

    # 5. side-safe exterior
    missing = Lt-C
    kinds = {'i': 0, 'ii': 0}
    for r in missing:
        y = W[r]
        assert lvl(y) == t+1
        if r[2] <= 1:
            assert set(down(r)) <= P
            kinds['ii'] += 1
        else:
            others = [z for z in down(y) if z != r]
            assert not any(z in X or z in E for z in others), ('unsafe', r, y)
            kinds['i'] += 1
    print('5. all %d missing cells use side-safe partners (rule i: %d, rule ii: %d): OK'
          % (len(missing), kinds['i'], kinds['ii']))

    # 6. the two sides
    def landing(T):
        down_h = [x for x in Xh if T[x] in Yn]
        assert len(down_h) == 1
        return T[down_h[0]] in YnL
    assert landing(left) is True and landing(right) is False
    exl = [x for x in X if x[2] == 2 and left[x] in O]
    exr = [x for x in X if x[2] == 2 and right[x] in O]
    assert len(exl) == 1 and exl[0][0] < a and len(exr) == 1 and exr[0][1] < b
    print('6. left tiling lands in the left half (exit %s), right tiling in the right half (exit %s): OK'
          % (exl[0], exr[0]))
    # 7. Lemma 3 exhaustively over all half-changing supports
    def land_half(dominoes):
        for u, v in dominoes:
            for c, z in ((u, v), (v, u)):
                if c in Xh and z in Yn:
                    return z in YnL
        return None
    regions = [('R', R)] + [(r, R | {r, W[r]}) for r in sorted(missing)]
    tested = blocked = 0
    for label, Z in regions:
        seen = set()
        for c in Xh:
            for cyc in cycles(c, Z):
                key = frozenset(cyc)
                if key in seen:
                    continue
                seen.add(key)
                m = len(cyc)
                A = [(cyc[i], cyc[(i+1) % m]) for i in range(0, m, 2)]
                B = [(cyc[i], cyc[(i+1) % m]) for i in range(1, m, 2)]
                ha, hb = land_half(A), land_half(B)
                if ha is None or hb is None or ha == hb:
                    continue
                tested += 1
                assert not perfect(Z - set(cyc)), ('half-changing move occurs', label, cyc)
                blocked += 1
    print('7. %d regions; %d half-changing supports through row h, every one has an untileable rest: OK'
          % (len(regions), tested))
    print('ALL CHECKS PASSED')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O.')
    main(sys.argv[1])
