"""Two-floor slabs, their flow and the moves along a line. Written from the text of the paper only.

A slab is (a, b, F): F[z][s] is the partner site of s on floor z, or 'V' (vertical) or 'O' (hole).
Sites are (x, y), black if x + y is even. Vertices are (i, j) with 0 <= i <= a, 0 <= j <= b.
"""
import random

def black(s): return (s[0] + s[1]) % 2 == 0
def sites(a, b): return [(x, y) for y in range(b) for x in range(a)]
def verts(s): return [(s[0] + i, s[1] + j) for j in (0, 1) for i in (0, 1)]
def near(a, b, s):
    x, y = s
    return [t for t in ((x+1, y), (x-1, y), (x, y+1), (x, y-1)) if 0 <= t[0] < a and 0 <= t[1] < b]

def d(F, v, s):
    return sum(1 for f in F if isinstance(f[s], tuple) and v in verts(f[s]))

def ends(F, a, b):
    """{v: {site: +1 (a line enters v out of the site) or -1 (a line leaves v into the site)}}"""
    E = {}
    for s in sites(a, b):
        for v in verts(s):
            val = (1 - d(F, v, s)) * (1 if black(s) else -1)
            if val: E.setdefault(v, {})[s] = val
    return E

def charge(F, s): return not all(isinstance(f[s], tuple) for f in F)

def arcs(F, a, b):
    """arcs (leaving vertex, face, entering vertex); half arcs (vertex, face, +1 out of the centre / -1 into it)"""
    A, H = [], []
    E = ends(F, a, b)
    for s in sites(a, b):
        lv = [v for v in verts(s) if E.get(v, {}).get(s) == -1]
        en = [v for v in verts(s) if E.get(v, {}).get(s) == 1]
        if charge(F, s):
            assert not (lv if black(s) else en)
            assert len(lv + en) in (2, 4)
            H += [(v, s, 1) for v in en] + [(v, s, -1) for v in lv]
        elif len(lv) == 1:
            assert abs(lv[0][0]-en[0][0]) == 1 == abs(lv[0][1]-en[0][1])
            A.append((lv[0], s, en[0]))
        elif len(lv) == 2:
            for u in lv:
                w, = [w for w in en if abs(w[0]-u[0]) + abs(w[1]-u[1]) == 1]
                A.append((u, s, w))
        else: assert not lv and not en
    return A, H

def ring(v):
    """the faces around v in counterclockwise order"""
    x, y = v
    return [(x, y), (x-1, y), (x-1, y-1), (x, y-1)]

def pairing(F, a, b, rnd):
    """a random non-crossing pairing: {(v, face the line comes from): face it goes to}"""
    P = {}
    for v, e in ends(F, a, b).items():
        o = [s for s in ring(v) if s in e]
        corner = v in ((0, 0), (a, 0), (0, b), (a, b))
        assert sum(e.values()) == (0 if not corner else 1 if black(o[0]) else -1)
        if corner: continue
        while o:
            k = [i for i in range(len(o)) if e[o[i]] != e[o[(i+1) % len(o)]]]
            i = rnd.choice(k); p, q = o[i], o[(i+1) % len(o)]
            if e[p] == -1: p, q = q, p
            P[(v, p)] = q
            o = [s for s in o if s not in (p, q)]
    return P

def lines(F, a, b, P):
    """every line that is not closed: list of steps, start and end are ('S', site) or ('C', box corner)"""
    A, H = arcs(F, a, b)
    out = {(u, s): w for u, s, w in A}
    E = ends(F, a, b); L = []
    starts = [(('S', s), v, s) for v, s, k in H if k == 1]
    for c in ((0, 0), (a, 0), (0, b), (a, b)):
        for s, k in E[c].items():
            if k == -1: starts.append((('C', c), None, (c, s)))
    for S, v, s in starts:
        faces, vs = [], []
        if S[0] == 'S': faces.append(s); vs.append(v)
        else:
            u, t = s
            faces.append(t)
            if (u, t) not in out: L.append((S, ('S', t), faces, vs)); continue
            vs.append(out[(u, t)])
        while True:
            v, s = vs[-1], faces[-1]
            if (v, s) not in P: T = ('C', v); vs.pop(); break
            t = P[(v, s)]; faces.append(t)
            if (v, t) not in out: T = ('S', t); break
            vs.append(out[(v, t)])
        L.append((S, T, faces, vs))
    return L

def valid(F, a, b):
    for z in (0, 1):
        for s in sites(a, b):
            p = F[z][s]
            if isinstance(p, tuple): assert F[z][p] == s and p in near(a, b, s)
            elif p == 'V': assert F[1-z][s] == 'V'
            else: assert p == 'O'

def random_slab(a, b, holes, rnd):
    """random slab: random holes and verticals, then random planar matchings; None if it fails"""
    S = sites(a, b); F = [{}, {}]
    for s in S:
        r = rnd.random()
        if r < holes:
            z = rnd.choice((0, 1)); F[z][s] = 'O'
            if rnd.random() < .3: F[1-z][s] = 'O'
        elif r < holes + .15: F[0][s] = F[1][s] = 'V'
    for z in (0, 1):
        free = [s for s in S if s not in F[z]]
        def opt(s): return [t for t in near(a, b, s) if t in left]
        left = set(free); trail = 0
        def go():
            nonlocal trail
            trail += 1
            if trail > 400: return False
            if not left: return True
            s = min(left, key=lambda s: (len(opt(s)), rnd.random()))
            for t in rnd.sample(opt(s), len(opt(s))):
                left.discard(s); left.discard(t); F[z][s] = t; F[z][t] = s
                if go(): return True
                left.add(s); left.add(t); del F[z][s], F[z][t]
            return False
        if not go(): return None
    return F
