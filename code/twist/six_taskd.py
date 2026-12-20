"""Checks for the winding identity and the twist accounting of notes/LOOPS.md section 5.

    python -B six_taskd.py

Identity.  gamma a closed lattice walk with winding function h on faces, w(q) the mean of
h over the four faces at a site q.  alpha a lattice walk q_0..q_r.  With
Delta(q_i) = q_{i+1} - q_{i-1} (q_{-1} = q_0, q_{r+1} = q_r) and Delta_gamma summed over
the visits of gamma,
    sum_i det(Delta_gamma(q_i), Delta_alpha(q_i)) = 4 (w(q_r) - w(q_0)).
Part 1: random lattice polygons (simple, from random grid regions) against random
self-avoiding walks, including walks ending on the polygon.
Part 2 (uncertified SAT construction): 6x6x6 tilings with a prescribed slab ring in
pair 0 or 1 enclosing a crossing; every cycle-arc cross term X of six_loops.analyse
must equal -4 sigma (w(last) - w(first)), sigma = +1 when the cycle is in the lower pair.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations
import random

from pysat.solvers import Cadical153

import landscape as ls
from six_loops import Shape, analyse


def det(u, v):
    return u[0] * v[1] - u[1] * v[0]


def heights(cyc):
    """Winding number of the closed walk cyc (list of points) for every face (x, y) = lower-left."""
    h = Counter()
    for (x0, y0), (x1, y1) in zip(cyc, cyc[1:] + cyc[:1]):
        if x0 == x1:                      # vertical step: crossing number of the ray to +x
            y = min(y0, y1)
            sgn = 1 if y1 > y0 else -1
            for x in range(x0 - 1, -60, -1):
                h[x, y] += sgn
    return h


def w_site(h, q):
    x, y = q
    return Fraction(h[x - 1, y - 1] + h[x, y - 1] + h[x - 1, y] + h[x, y], 4)


def deltas(walk, closed):
    out = Counter()
    r = len(walk)
    for i, q in enumerate(walk):
        if closed:
            a, b = walk[i - 1], walk[(i + 1) % r]
        else:
            a = walk[i - 1] if i > 0 else q
            b = walk[i + 1] if i < r - 1 else q
        d = (b[0] - a[0], b[1] - a[1])
        out[q] = (out[q][0] + d[0], out[q][1] + d[1]) if q in out else d
    return out


def random_polygon(rnd, size):
    """Boundary of a random 4-connected, hole-free union of grid squares, as a closed walk."""
    cells = {(0, 0)}
    for _ in range(rnd.randint(1, size)):
        x, y = rnd.choice(sorted(cells))
        dx, dy = rnd.choice([(1, 0), (-1, 0), (0, 1), (0, -1)])
        cells.add((x + dx, y + dy))
    # boundary edges oriented counterclockwise around each cell
    edges = Counter()
    for x, y in cells:
        for e in [((x, y), (x + 1, y)), ((x + 1, y), (x + 1, y + 1)),
                  ((x + 1, y + 1), (x, y + 1)), ((x, y + 1), (x, y))]:
            if (e[1], e[0]) in edges:
                edges[(e[1], e[0])] -= 1
                if not edges[(e[1], e[0])]:
                    del edges[(e[1], e[0])]
            else:
                edges[e] += 1
    nxt = {}
    for a, b in edges:
        nxt.setdefault(a, []).append(b)
    if any(len(v) != 1 for v in nxt.values()):
        return None                       # pinch point: skip (not a simple curve)
    start = min(nxt)
    cyc = [start]
    while nxt[cyc[-1]][0] != start:
        cyc.append(nxt[cyc[-1]][0])
    if len(cyc) != len(nxt):
        return None                       # several boundary components (a hole)
    return cyc if rnd.random() < 0.5 else cyc[::-1]


def random_walk(rnd, length, near):
    q = (rnd.randint(-3, 5), rnd.randint(-3, 5))
    if rnd.random() < 0.5:
        q = rnd.choice(near)
    walk = [q]
    for _ in range(length):
        opts = [(q[0] + dx, q[1] + dy) for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1))]
        opts = [o for o in opts if o not in walk]
        if not opts:
            break
        q = rnd.choice(opts)
        walk.append(q)
    return walk


def part1(trials=20000, seed=7):
    rnd = random.Random(seed)
    stats = Counter()
    for _ in range(trials):
        cyc = random_polygon(rnd, 12)
        if cyc is None:
            continue
        h = heights(cyc)
        walk = random_walk(rnd, rnd.randint(1, 12), cyc)
        dg, da = deltas(cyc, True), deltas(walk, False)
        lhs = sum(det(dg[q], da[q]) for q in set(dg) & set(da))
        rhs = 4 * (w_site(h, walk[-1]) - w_site(h, walk[0]))
        stats['ok' if lhs == rhs else 'MISMATCH'] += 1
        stats['end on curve' if walk[-1] in dg or walk[0] in dg else 'ends off curve'] += 1
        stats[f'value {lhs}'] += 1
        # closed alpha: the sum must vanish
        cyc2 = random_polygon(rnd, 8)
        if cyc2 is not None:
            off = (rnd.randint(-3, 3), rnd.randint(-3, 3))
            cyc2 = [(x + off[0], y + off[1]) for x, y in cyc2]
            d2 = deltas(cyc2, True)
            s = sum(det(dg[q], d2[q]) for q in set(dg) & set(d2))
            stats['closed-closed ok' if s == 0 else 'CLOSED-CLOSED MISMATCH'] += 1
    print('part 1 (random curves):', dict(sorted(stats.items())))


def part2(per_ring=40, seed=3):
    L = M = N = 6
    n, pos, _, _, _ = ls.setup(L, M, N)
    s = L * M
    idx = lambda x, y, z: x + L * (y + M * z)
    var, incident = {}, [[] for _ in range(n)]
    for p in range(n):
        for st in (1, L, s):
            q = p + st
            if q < n and sum(abs(u - v) for u, v in zip(pos[p], pos[q])) == 1:
                var[p, q] = len(var) + 1
                incident[p].append(var[p, q])
                incident[q].append(var[p, q])
    base = []
    for nb in incident:
        base.append(nb)
        base.extend([-u, -v] for u, v in combinations(nb, 2))

    def ring(x0, y0, x1, y1):
        pts = [(x, y0) for x in range(x0, x1)] + [(x1, y) for y in range(y0, y1)]
        pts += [(x, y1) for x in range(x1, x0, -1)] + [(x0, y) for y in range(y1, y0, -1)]
        return pts
    rings = [(ring(1, 1, 4, 4), 0), (ring(0, 0, 5, 5), 1), (ring(1, 1, 4, 4), 1), (ring(0, 1, 3, 4), 2),
             (ring(1, 0, 4, 3), 1), (ring(1, 1, 5, 5), 1)]
    sh = Shape(L, M, N)
    rnd = random.Random(seed)
    stats = Counter()
    for pts, j in rings:
        forced = []
        for i, (a, b) in enumerate(zip(pts, pts[1:] + pts[:1])):
            z = 2 * j + (i % 2)
            p, q = idx(*a, z), idx(*b, z)
            forced.append([var[min(p, q), max(p, q)]])
        # a crossing inside the ring at a level not touching pair j (or touching it: both are tested)
        for cx, cy in [(2, 2), (3, 3), (2, 3), (1, 2)]:
            for g in range(2, N, 2):
                c = [[var[idx(cx, cy, g - 1), idx(cx, cy, g)]]]
                with Cadical153(bootstrap_with=base + forced + c) as S:
                    got = 0
                    while got < per_ring // 4:
                        S.set_phases([v if rnd.random() < 0.5 else -v for v in range(1, len(var) + 1)])
                        if not S.solve():
                            stats['ring/crossing infeasible'] += 1
                            break
                        model = set(S.get_model())
                        t = bytearray(n)
                        block = []
                        for (p, q), v in var.items():
                            if v in model:
                                t[p], t[q] = q, p
                                block.append(-v)
                        S.add_clause(block)
                        got += 1
                        A = analyse(bytes(t), sh)
                        for X, jj, cyc, kk, arc in A['ca']:
                            h = heights([(p % L, p // L) for p in cyc])
                            dw = w_site(h, (arc[-1] % L, arc[-1] // L)) - w_site(h, (arc[0] % L, arc[0] // L))
                            sigma = 1 if jj < kk else -1
                            stats['ok' if X == -4 * sigma * dw else 'MISMATCH'] += 1
                            ins = sum(w_site(h, (e % L, e // L)) != 0 for e in (arc[0], arc[-1]))
                            stats[f'X={X} ends with nonzero winding={ins}'] += 1
                        stats['tilings'] += 1
                        stats['closed-closed X != 0'] += A['X_cc'] != 0
                        for k2, v2 in part3(bytes(t), A, L, M, N).items():
                            stats[k2] += v2
    print('part 2 (SAT tilings with rings):', dict(sorted(stats.items(), key=str)))


def part3(t, A, L, M, N):
    """(a) enc = -sum over crossings p between pairs k, k+1 of (-1)^(x+y) (Wd_k(p) + Wd_k+1(p));
    (b) inside every closed curve of pair k the colour-signed crossings below equal those above."""
    s = L * M
    st = Counter()
    K = N // 2
    wd = []
    for k in range(K):
        hs = [heights([(p % L, p // L) for p in cyc]) for cyc in A['pairs'][k]['cycles']]
        wd.append(hs)
    def Wd(k, p):
        return sum(w_site(h, (p % L, p // L)) for h in wd[k])
    rhs = 0
    for g in range(2, N, 2):
        k = g // 2 - 1
        for p in range(s):
            if t[p + s * (g - 1)] == p + s * g:
                r = 1 if (p % L + p // L) % 2 == 0 else -1
                rhs += -r * (Wd(k, p) + Wd(k + 1, p))
    st['formula (a) ok' if rhs == A['X_ca'] / 4 else 'FORMULA (a) MISMATCH'] += 1
    for k in range(K):
        for h in wd[k]:
            q = {}
            for g in (2 * k, 2 * k + 2):
                if 2 <= g <= N - 2:
                    q[g] = sum((1 if (p % L + p // L) % 2 == 0 else -1)
                               for p in range(s) if t[p + s * (g - 1)] == p + s * g
                               and w_site(h, (p % L, p // L)) != 0)
                else:
                    q[g] = 0
            st['balance (b) ok' if q[2 * k] == q[2 * k + 2] else 'BALANCE (b) FAILS'] += 1
            st[f'charge enclosed {q[2 * k]}'] += 1
    return st


if __name__ == '__main__':
    part1()
    part2()
