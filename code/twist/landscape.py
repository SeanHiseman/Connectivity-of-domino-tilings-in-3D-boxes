"""Twist landscape of a small box: flip components, their twist, and trit edges.

Usage: python landscape.py L M N

Twist follows Milet-Saldanha (arXiv 1410.7693, Def. 3.4) with u = e_z:
Tw(t) = sum over ordered pairs (d0, d1) of dominoes with d1 meeting the open
z-shade of d0 of det(v(d1), v(d0), e_z) / 4, where v(d) = black centre minus
white centre.  The script checks that Tw is an integer, constant under flips
and changed by exactly +-1 by trits, before it reports anything.
"""
import sys
from collections import defaultdict


def setup(L, M, N):
    n = L * M * N
    def idx(x, y, z): return x + L * (y + M * z)
    pos = [(i % L, (i // L) % M, i // (L * M)) for i in range(n)]
    inside = lambda x, y, z: 0 <= x < L and 0 <= y < M and 0 <= z < N
    squares = []  # 4-cycles a,b,c,d
    for z in range(N):
        for y in range(M):
            for x in range(L):
                for (e1, e2) in [((1, 0, 0), (0, 1, 0)), ((1, 0, 0), (0, 0, 1)), ((0, 1, 0), (0, 0, 1))]:
                    p = [(x, y, z), (x + e1[0], y + e1[1], z + e1[2]),
                         (x + e1[0] + e2[0], y + e1[1] + e2[1], z + e1[2] + e2[2]),
                         (x + e2[0], y + e2[1], z + e2[2])]
                    if all(inside(*q) for q in p):
                        squares.append([idx(*q) for q in p])
    hexes = []  # 6-cycles: cube minus a pair of opposite corners
    for z in range(N - 1):
        for y in range(M - 1):
            for x in range(L - 1):
                corners = [(x + a, y + b, z + c) for a in (0, 1) for b in (0, 1) for c in (0, 1)]
                for c0 in corners:
                    if c0[0] != x:
                        continue
                    c1 = (2 * x + 1 - c0[0], 2 * y + 1 - c0[1], 2 * z + 1 - c0[2])
                    rest = [q for q in corners if q != c0 and q != c1]
                    # order the 6 cells as a cycle
                    adj = lambda p, q: sum(abs(p[i] - q[i]) for i in range(3)) == 1
                    cyc = [rest[0]]
                    while len(cyc) < 6:
                        for q in rest:
                            if q not in cyc and adj(cyc[-1], q):
                                cyc.append(q)
                                break
                    assert adj(cyc[-1], cyc[0])
                    hexes.append([idx(*q) for q in cyc])
    return n, pos, idx, squares, hexes


def tilings(L, M, N):
    n = L * M * N
    def idx(x, y, z): return x + L * (y + M * z)
    part = [-1] * n
    out = []
    def rec(i):
        while i < n and part[i] >= 0:
            i += 1
        if i == n:
            out.append(bytes(part))
            return
        x, y, z = i % L, (i // L) % M, i // (L * M)
        for (dx, dy, dz) in [(1, 0, 0), (0, 1, 0), (0, 0, 1)]:
            if x + dx < L and y + dy < M and z + dz < N:
                j = idx(x + dx, y + dy, z + dz)
                if part[j] < 0:
                    part[i] = j; part[j] = i
                    rec(i + 1)
                    part[i] = -1; part[j] = -1
    rec(0)
    return out


def twist4(t, pos):
    """4 * Tw(t) with u = e_z (integer)."""
    hor = []
    for a in range(len(t)):
        b = t[a]
        if a < b and pos[a][2] == pos[b][2]:
            black, white = (a, b) if sum(pos[a]) % 2 == 0 else (b, a)
            v = tuple(pos[black][k] - pos[white][k] for k in range(3))
            hor.append((pos[a][2], {pos[a][:2], pos[b][:2]}, v))
    s = 0
    for (z0, P0, v0) in hor:
        for (z1, P1, v1) in hor:
            if z1 > z0 and P0 & P1:
                s += v1[0] * v0[1] - v1[1] * v0[0]  # det(v1, v0, e_z)
    return s


def moves(t, squares, hexes):
    """Yield (kind, new tiling)."""
    edit, freeze = (bytearray, bytes) if len(t) <= 256 else (list, tuple)
    for (a, b, c, d) in squares:
        if t[a] == b and t[c] == d:
            u = edit(t); u[a] = d; u[d] = a; u[b] = c; u[c] = b
            yield 'f', freeze(u)
        elif t[a] == d and t[b] == c:
            u = edit(t); u[a] = b; u[b] = a; u[c] = d; u[d] = c
            yield 'f', freeze(u)
    for h in hexes:
        for s in (0, 1):
            if all(t[h[(s + 2 * k) % 6]] == h[(s + 2 * k + 1) % 6] for k in range(3)):
                u = edit(t)
                for k in range(3):
                    p, q = h[(s + 2 * k + 1) % 6], h[(s + 2 * k + 2) % 6]
                    u[p] = q; u[q] = p
                yield 't', freeze(u)


def find(par, a):
    while par[a] != a:
        par[a] = par[par[a]]
        a = par[a]
    return a


def main(L, M, N):
    n, pos, idx, squares, hexes = setup(L, M, N)
    T = tilings(L, M, N)
    ix = {t: i for i, t in enumerate(T)}
    tw = []
    for t in T:
        w = twist4(t, pos)
        assert w % 4 == 0, 'twist not an integer'
        tw.append(w // 4)
    par = list(range(len(T)))
    trit_edges = []
    for i, t in enumerate(T):
        for kind, u in moves(t, squares, hexes):
            j = ix[u]
            if kind == 'f':
                assert tw[i] == tw[j], 'flip changed twist'
                ri, rj = find(par, i), find(par, j)
                if ri != rj:
                    par[ri] = rj
            else:
                assert abs(tw[i] - tw[j]) == 1, 'trit did not change twist by 1'
                trit_edges.append((i, j))
    comp = [find(par, i) for i in range(len(T))]
    members = defaultdict(list)
    for i, c in enumerate(comp):
        members[c].append(i)
    up = set(); down = set()
    full = list(range(len(T)))
    for (i, j) in trit_edges:
        if tw[j] > tw[i]:
            up.add(comp[i])
        else:
            down.add(comp[i])
    # whole flip+trit connectivity
    par2 = {c: c for c in members}
    def f2(a):
        while par2[a] != a:
            par2[a] = par2[par2[a]]; a = par2[a]
        return a
    for (i, j) in trit_edges:
        a, b = f2(comp[i]), f2(comp[j])
        if a != b:
            par2[a] = b
    ncomp_all = len({f2(c) for c in members})
    tmax = max(tw); tmin = min(tw)
    print(f'box {L}x{M}x{N}: {len(T)} tilings, twist range [{tmin},{tmax}], '
          f'flip components {len(members)}, flip+trit components {ncomp_all}')
    by_level = defaultdict(list)
    for c, ms in members.items():
        by_level[tw[ms[0]]].append(c)
    for lev in sorted(by_level):
        cs = by_level[lev]
        sizes = sorted((len(members[c]) for c in cs), reverse=True)
        noup = [c for c in cs if c not in up]
        nodown = [c for c in cs if c not in down]
        print(f'  twist {lev:+d}: {len(cs)} flip comps, sizes {sizes[:6]}{"..." if len(sizes) > 6 else ""}; '
              f'without up-trit {len(noup)}, without down-trit {len(nodown)}')
    bad = [c for c in members if c not in up and tw[members[c][0]] < tmax]
    print(f'  TC1 violations (no up-trit, twist below max): {len(bad)}')
    for c in bad[:5]:
        ms = members[c]
        print(f'    comp size {len(ms)}, twist {tw[ms[0]]}, example {list(T[ms[0]])}')
    fun = [c for c in members if (tw[members[c][0]] > 0 and c not in down) or (tw[members[c][0]] < 0 and c not in up)]
    print(f'  funnel violations (no trit toward twist 0): {len(fun)}; twist-0 flip comps: {len(by_level[0])}')
    for c in fun[:5]:
        ms = members[c]
        print(f'    comp size {len(ms)}, twist {tw[ms[0]]}, example {list(T[ms[0]])}')
    top = by_level[tmax]
    print(f'  TC2 (single flip comp at max twist): {len(top) == 1} ({len(top)} comps)')
    return T, tw, comp, members, up, down


if __name__ == '__main__':
    L, M, N = map(int, sys.argv[1:4])
    main(L, M, N)
