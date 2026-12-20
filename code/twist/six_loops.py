"""Slab curves, crossing loops and the enclosure count of one tiling (N even).

Written for notes/LOOPS.md, independently of loops.py except for its conventions.
Sites are p = x + L*y.  Pair j holds floors 2j, 2j+1.  In pair j a site is
  a jewel     vertical from 2j to 2j+1,
  a through   site with verticals 2j -> 2j-1 and 2j+1 -> 2j+2,
  an end      site with exactly one of its two floors crossing out of the pair,
  on a curve  otherwise (both floors horizontal).
Orientation: at a site with x+y even the curve leaves along its floor-2j edge, at an
odd site along its floor-2j+1 edge.  Then W_j(p) = d_2j(p) - d_2j+1(p) equals
(-1)^(x+y) (next - prev), and every curve is a directed path or cycle.
"""


def det(u, v):
    return u[0] * v[1] - u[1] * v[0]


class Shape:
    def __init__(self, L, M, N):
        self.L, self.M, self.N, self.s, self.k = L, M, N, L * M, N // 2

    def xy(self, p):
        return p % self.L, p // self.L


def analyse(t, sh):
    L, s, N, k = sh.L, sh.s, sh.N, sh.k
    up = [[t[p + s * z] == p + s * (z + 1) for p in range(s)] for z in range(N)]
    dn = [[t[p + s * z] == p + s * (z - 1) for p in range(s)] for z in range(N)]
    d = [[None] * s for _ in range(N)]
    for z in range(N):
        for p in range(s):
            if not up[z][p] and not dn[z][p]:
                q = t[p + s * z] - s * z
                d[z][p] = (q % L - p % L, q // L - p // L)
    W = [[None] * s for _ in range(k)]
    pairs = []
    for j in range(k):
        lo, hi = 2 * j, 2 * j + 1
        info = {'arcs': [], 'cycles': [], 'jewels': [], 'through': []}
        nxt, prv = {}, {}
        for p in range(s):
            a, b = d[lo][p], d[hi][p]
            W[j][p] = ((a or (0, 0))[0] - (b or (0, 0))[0], (a or (0, 0))[1] - (b or (0, 0))[1])
            if up[lo][p]:
                info['jewels'].append(p)
                continue
            if a is None and b is None:
                info['through'].append(p)
                continue
            even = sum(sh.xy(p)) % 2 == 0
            out, inn = (a, b) if even else (b, a)
            if out is not None:
                nxt[p] = p + out[0] + L * out[1]
            if inn is not None:
                prv[p] = p + inn[0] + L * inn[1]
        seen = set()
        for p in list(nxt) + list(prv):
            if p in seen or p in prv:
                continue
            arc = [p]                      # p has no predecessor: start of an arc
            seen.add(p)
            while arc[-1] in nxt:
                arc.append(nxt[arc[-1]])
                seen.add(arc[-1])
            info['arcs'].append(arc)
        for p in nxt:
            if p in seen:
                continue
            cyc = [p]
            seen.add(p)
            while nxt[cyc[-1]] != p:
                cyc.append(nxt[cyc[-1]])
                seen.add(cyc[-1])
            info['cycles'].append(cyc)
        for arc in info['arcs']:
            for e in (arc[0], arc[-1]):
                assert dn[lo][e] or up[hi][e]
        pairs.append(info)
    E = sum(up[g - 1][p] for g in range(2, N, 2) for p in range(s))
    O = sum(up[g - 1][p] for g in range(1, N, 2) for p in range(s))
    thr = sum(len(P['through']) for P in pairs)
    # crossing loops: union-find on (j, 'arc', i) and (j, 'thr', p), joined by crossings at gap 2j+2
    owner = {}
    for j, P in enumerate(pairs):
        for i, arc in enumerate(P['arcs']):
            for e in (arc[0], arc[-1]):
                owner[j, e] = (j, 'arc', i)
        for p in P['through']:
            owner[j, p] = (j, 'thr', p)
    par = {v: v for v in owner.values()}

    def find(x):
        while par[x] != x:
            par[x] = par[par[x]]
            x = par[x]
        return x
    for g in range(2, N, 2):
        for p in range(s):
            if up[g - 1][p]:
                a, b = find(owner[g // 2 - 1, p]), find(owner[g // 2, p])
                if a != b:
                    par[a] = b
    loops = {}
    for v in par:
        loops.setdefault(find(v), []).append(v)
    # Cross terms X_jk = -sum_p det(W_j(p), W_k(p)) for j < k, split by the curves through p.
    # Jewels, through sites and doubles have W = 0, so only curve sites contribute.
    def X(j, c1, kk, c2):
        lo, hi = (j, kk) if j < kk else (kk, j)
        return -sum(det(W[lo][p], W[hi][p]) for p in set(c1).intersection(c2))
    X_cc = X_aa = 0
    ca = []                       # (X, j, cycle, kk, arc) for every closed cycle and arc in other pairs
    for j in range(k):
        for kk in range(k):
            if kk == j:
                continue
            for cyc in pairs[j]['cycles']:
                for arc in pairs[kk]['arcs']:
                    ca.append((X(j, cyc, kk, arc), j, cyc, kk, arc))
                if kk > j:
                    for cyc2 in pairs[kk]['cycles']:
                        X_cc += X(j, cyc, kk, cyc2)
            if kk > j:
                for arc in pairs[j]['arcs']:
                    for arc2 in pairs[kk]['arcs']:
                        X_aa += X(j, arc, kk, arc2)
    S = [-sum(det(d[2 * j][p] or (0, 0), d[2 * j + 1][p] or (0, 0)) * -1 for p in range(s))
         for j in range(k)]       # w_z = (-1)^z d_z, so det(w_2j, w_2j+1) = -det(d_2j, d_2j+1)
    return {'pairs': pairs, 'W': W, 'E': E, 'O': O, 'thr': thr, 'loops': list(loops.values()),
            'X_cc': X_cc, 'X_ca': sum(x[0] for x in ca), 'X_aa': X_aa, 'ca': ca, 'S': S,
            'up': up, 'dn': dn}


def loop_vertices(A):
    """(p, j) for every site of every arc and every through site."""
    out = []
    for j, P in enumerate(A['pairs']):
        for arc in P['arcs']:
            out.extend((p, j) for p in arc)
        out.extend((p, j) for p in P['through'])
    return out


def nearest_levels(A, p, j):
    """Crossing levels (even gaps) nearest along the curve to vertex (p, j)."""
    P = A['pairs'][j]
    if p in P['through']:
        return [2 * j, 2 * j + 2], 0
    for arc in P['arcs']:
        if p in arc:
            i = arc.index(p)
            lv = []
            for e, dist in ((arc[0], i), (arc[-1], len(arc) - 1 - i)):
                lv.append((dist, 2 * j if A['dn'][2 * j][e] else 2 * j + 2))
            best = min(x for x, _ in lv)
            return sorted({g for x, g in lv if x == best}), best
    raise ValueError('not a loop vertex')


def winding(cyc, pt, sh):
    """Winding number of the closed lattice polygon cyc around the point pt (floats)."""
    import math
    tot = 0.0
    pts = [sh.xy(p) for p in cyc]
    for (x0, y0), (x1, y1) in zip(pts, pts[1:] + pts[:1]):
        a0 = math.atan2(y0 - pt[1], x0 - pt[0])
        a1 = math.atan2(y1 - pt[1], x1 - pt[0])
        da = a1 - a0
        while da > math.pi:
            da -= 2 * math.pi
        while da < -math.pi:
            da += 2 * math.pi
        tot += da
    return tot / (2 * math.pi)


def run_levels(A, p, g, step):
    """Crossing levels met going straight from level g at column p through through sites."""
    out = [g]
    while True:
        j = g // 2 if step > 0 else g // 2 - 1          # pair entered by the crossing at g
        if j < 0 or j >= len(A['pairs']) or p not in A['pairs'][j]['through']:
            return out
        g += 2 * step
        out.append(g)


def nearest_levels_loop(A, p, j):
    """Rule R2: nearest crossing levels along the loop, horizontal steps counted, vertical free.
    The nearest end's crossing level and every level of the straight vertical run through it."""
    P = A['pairs'][j]
    if p in P['through']:
        return sorted(set(run_levels(A, p, 2 * j, -1) + run_levels(A, p, 2 * j + 2, 1)))
    for arc in P['arcs']:
        if p in arc:
            i = arc.index(p)
            ends = [(i, arc[0]), (len(arc) - 1 - i, arc[-1])]
            best = min(d for d, _ in ends)
            lv = set()
            for d, e in ends:
                if d == best:
                    if A['dn'][2 * j][e]:
                        lv |= set(run_levels(A, e, 2 * j, -1))
                    else:
                        lv |= set(run_levels(A, e, 2 * j + 2, 1))
            return sorted(lv)
    raise ValueError('not a loop vertex')


def far_levels_loop(A, p, j):
    """Rule R3: like R2 but keep only the far end of each vertical run (where the loop turns
    horizontal again); at a through vertex both ends of its run."""
    P = A['pairs'][j]
    if p in P['through']:
        return sorted({run_levels(A, p, 2 * j, -1)[-1], run_levels(A, p, 2 * j + 2, 1)[-1]})
    for arc in P['arcs']:
        if p in arc:
            i = arc.index(p)
            ends = [(i, arc[0]), (len(arc) - 1 - i, arc[-1])]
            best = min(d for d, _ in ends)
            lv = set()
            for d, e in ends:
                if d == best:
                    run = run_levels(A, e, 2 * j, -1) if A['dn'][2 * j][e] else run_levels(A, e, 2 * j + 2, 1)
                    lv.add(run[-1])
            return sorted(lv)
    raise ValueError('not a loop vertex')
