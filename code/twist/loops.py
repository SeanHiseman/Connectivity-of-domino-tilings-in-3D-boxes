"""Slab curves and crossing loops of a tiling with N even.

Pair floors (0,1), (2,3), ...  R0 is the tiling with a vertical domino in every pair at
every site.  The alternating cycles of T and R0, seen from above, are the slab curves:
in slab j, join p to its floor-2j partner and to its floor-(2j+1) partner.  Sites with a
crossing domino (to the slab above or below) are curve ends.  Each crossing domino joins
an end in one slab to an end in the next, so the curves with ends link up into closed
crossing loops.  T is a stack of two-floor tilings exactly when it has no crossing loop.

Checks on every tiling of the box:
 1. column formula   4 Tw = - sum_p sum_{z<h} det(w_z(p), w_h(p)),  w_z = (-1)^z d_z
 2. slab split       4 Tw = sum_j S_j + sum_{j<k} X_jk,  X_jk = - sum_p det(W_j(p), W_k(p))
                     with W_j(p) = d_2j(p) - d_2j+1(p), and W_j(p) = +-tangent of the slab-j curve at p
 3. closed curves    X between two closed slab curves in different slabs is 0 (tested pair by pair)
 4. loop count       every crossing domino lies on exactly one crossing loop
Usage: python loops.py L M N
"""
import sys
from collections import Counter

import landscape as ls


def det(a, b):
    return a[0] * b[1] - a[1] * b[0]


def steps(t, L, M, N):
    """d[z][p]: vector from site p on floor z to its partner if horizontal, else (0,0); kind: 'u','d','h'."""
    s = L * M
    d = [[(0, 0)] * s for _ in range(N)]
    kind = [[''] * s for _ in range(N)]
    for z in range(N):
        for p in range(s):
            i = p + s * z
            j = t[i]
            if j == i + s:
                kind[z][p] = 'u'
            elif j == i - s:
                kind[z][p] = 'd'
            else:
                q = j - s * z
                d[z][p] = (q % L - p % L, q // L - p // L)
                kind[z][p] = 'h'
    return d, kind


def slab_curves(d, kind, L, M, j):
    """Components of slab j: list of (vertices, closed?)."""
    s = L * M
    adj = {p: [] for p in range(s)}
    for z in (2 * j, 2 * j + 1):
        for p in range(s):
            if kind[z][p] == 'h':
                q = p + d[z][p][0] + L * d[z][p][1]
                adj[p].append(q)
    seen, out = set(), []
    for p in range(s):
        if p in seen or not adj[p]:
            continue
        comp, stack = [], [p]
        seen.add(p)
        while stack:
            u = stack.pop(); comp.append(u)
            for v in adj[u]:
                if v not in seen:
                    seen.add(v); stack.append(v)
        out.append((comp, all(len(adj[u]) == 2 for u in comp)))
    return out


def main(L, M, N):
    n, pos, _, _, _ = ls.setup(L, M, N)
    T = ls.tilings(L, M, N)
    s, k = L * M, N // 2
    bad = Counter()
    loops_hist = Counter()
    for t in T:
        tw4 = ls.twist4(t, pos)
        d, kind = steps(t, L, M, N)
        w = [[((-1) ** z * d[z][p][0], (-1) ** z * d[z][p][1]) for p in range(s)] for z in range(N)]
        col = -sum(det(w[z][p], w[h][p]) for p in range(s) for z in range(N) for h in range(z + 1, N))
        bad['column'] += col != tw4
        W = [[(d[2 * j][p][0] - d[2 * j + 1][p][0], d[2 * j][p][1] - d[2 * j + 1][p][1]) for p in range(s)]
             for j in range(k)]
        S = [-sum(det(w[2 * j][p], w[2 * j + 1][p]) for p in range(s)) for j in range(k)]
        X = {(a, b): -sum(det(W[a][p], W[b][p]) for p in range(s)) for a in range(k) for b in range(a + 1, k)}
        bad['split'] += sum(S) + sum(X.values()) != tw4
        curves = [slab_curves(d, kind, L, M, j) for j in range(k)]
        for a in range(k):
            for b in range(a + 1, k):
                for ca, closed_a in curves[a]:
                    if not closed_a:
                        continue
                    for cb, closed_b in curves[b]:
                        if closed_b:
                            sa, sb = set(ca), set(cb)
                            bad['closed'] += sum(det(W[a][p], W[b][p]) for p in sa & sb) != 0
        # crossing loops: union-find on slab arcs, joined through crossing dominoes
        par = {}
        def f(x):
            while par[x] != x:
                par[x] = par[par[x]]; x = par[x]
            return x
        for j in range(k):
            for comp, closed in curves[j]:
                if not closed:
                    key = (j, min(comp))
                    par[key] = key
                    for p in comp:
                        par[(j, p, 'end')] = key
        cross = 0
        for g in range(2, N, 2):          # crossing domino from floor g-1 (slab g/2-1) to floor g (slab g/2)
            for p in range(s):
                if kind[g - 1][p] == 'u':
                    cross += 1
                    lo, hi = (g // 2 - 1, p, 'end'), (g // 2, p, 'end')
                    for x in (lo, hi):    # a through site (crossings above and below p) is its own arc
                        if x not in par:
                            par[x] = x
                    ra, rb = f(lo), f(hi)
                    if ra != rb:
                        par[ra] = rb
        roots = {f(x) for x in par}
        loops_hist[(cross, len(roots) if cross else 0)] += 1
        bad['parity'] += cross % 2
    print(f'{L}x{M}x{N}: {len(T)} tilings; failures {dict(bad)}')
    print('  (crossing dominoes, crossing loops): tilings', sorted(loops_hist.items())[:12])


if __name__ == '__main__':
    main(*map(int, sys.argv[1:4]))
