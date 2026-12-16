"""Shared tools for notes/LAYERS.md.  Python standard library only.

Far-corner coordinates: u = far - x, layer l = {u : |u| = l}.  Neighbors of u are u-e_m (layer l-1) and u+e_m (layer l+1).
World(t, far): the region consists of the layers < t and a set C of cells of layer t, inside the box with far distances `far` (None: no low walls).
"""
from functools import lru_cache
from itertools import product, combinations

def minus(u, m): return tuple(v-(n == m) for n, v in enumerate(u))
def plus(u, m): return tuple(v+(n == m) for n, v in enumerate(u))

@lru_cache(None)
def neighbors(u): return [minus(u, m) for m in range(3)]+[plus(u, m) for m in range(3)]

def solve(black, white, mate=None):
    """a tiling of black + white as a dict white -> black, or None; starts from the valid part of `mate`"""
    if len(black) != len(white): return None
    mate = {w: x for w, x in (mate or {}).items() if w in white and x in black}; inv = {x: w for w, x in mate.items()}
    for x0 in black:
        if x0 in inv: continue
        prev = {}; todo = [x0]; end = None
        for x in todo:
            for w in neighbors(x):
                if w in white and w not in prev:
                    prev[w] = x
                    if w not in mate: end = w; break
                    todo.append(mate[w])
            if end: break
        if not end: return None
        while end: x = prev[end]; nxt = inv.get(x); mate[end] = x; inv[x] = end; end = nxt
    return mate

class World:
    def __init__(self, t, far=None):
        self.t = t; far = far or (t, t, t); layer = lambda l: [u for u in product(*(range(a+1) for a in far)) if sum(u) == l]
        self.top = layer(t); self.L = layer(t-1); self.idx = {u: n for n, u in enumerate(self.L)}; self.all = (1 << len(self.L))-1
        self.white = {u for l in range(t-2, -1, -2) for u in layer(l)}; self.black = {u for l in range(t-3, -1, -2) for u in layer(l)}
        self.size = len(self.L)-len(self.white)+len(self.black)  # |C| for which the numbers of black and white cells agree
        self.tilings = {}; self.links = {}
    def bits(self, S): return sum(1 << self.idx[x] for x in S)
    def cells(self, b): return {x for x in self.L if b >> self.idx[x] & 1}
    def above(self, h):
        """a tiling of the layers < t-1 together with the set h of layer t-1, or None"""
        if h not in self.tilings: self.tilings[h] = solve(self.black | self.cells(h), self.white)
        return self.tilings[h]
    def link(self, hp, c, i, j):
        """hp = unused cells of layer t-1 together with the partner of c.  Is there a tiling with a flip or trit that turns c from c-e_i to c-e_j?"""
        if (hp, c, i, j) not in self.links:
            k = 3-i-j; d, g = minus(c, i), minus(c, j); B = self.black | self.cells(hp); p = minus(d, j); M = self.above(hp & ~(1 << self.idx[d]))
            r = solve(B-{d, g}, self.white-{p}, M) is not None
            if not r and c[k]: h, b = minus(g, k), minus(d, k); r = solve(B-{d, g, minus(p, k)}, self.white-{h, b}, M) is not None
            self.links[hp, c, i, j] = r
        return self.links[hp, c, i, j]
    def hexagons(self, C):
        """the triples of positions in C whose cells are q-e_0, q-e_1, q-e_2"""
        pos = {c: n for n, c in enumerate(C)}
        return [[pos[minus(q, m)] for m in range(3)] for q in {plus(c, 0) for c in C} if all(q[m] and minus(q, m) in pos for m in range(3))]
    def components(self, C):
        """(number of states, number of components under links), or None if the region has no tiling.  A state is a tuple of directions for sorted(C)."""
        C = sorted(C); states = [((), 0)]
        for c in C: states = [(M+(m,), F | 1 << self.idx[minus(c, m)]) for M, F in states for m in range(3) if c[m] and not F >> self.idx[minus(c, m)] & 1]
        good = {M: F for M, F in states if self.above(self.all & ~F) is not None}
        if not good: return None
        par = {M: M for M in good}; left = len(good)
        def find(x):
            while par[x] != x: par[x] = par[par[x]]; x = par[x]
            return x
        hexagons = self.hexagons(C)
        for M, F in good.items():
            for n, m in enumerate(M):
                for m2 in range(m+1, 3):
                    N = M[:n]+(m2,)+M[n+1:]
                    if N in good and find(M) != find(N) and self.link((self.all & ~F) | 1 << self.idx[minus(C[n], m)], C[n], m, m2): par[find(M)] = find(N); left -= 1
            for h in hexagons:
                if all(M[h[m]] == (m+1) % 3 for m in range(3)):
                    N = list(M)
                    for m in range(3): N[h[m]] = (m+2) % 3
                    N = tuple(N)
                    if find(M) != find(N): par[find(M)] = find(N); left -= 1
        return len(good), left

def region_moves(R):
    """all flips and trits of the cell set R, as pairs of sets of dominoes, found directly from 2x2x1 blocks and 2x2x2 cubes"""
    E = ((1, 0, 0), (0, 1, 0), (0, 0, 1)); add = lambda a, b: tuple(x+y for x, y in zip(a, b)); out = []; lo = [min(u[m] for u in R)-1 for m in range(3)]; hi = [max(u[m] for u in R)+1 for m in range(3)]
    for q in product(*(range(a, b) for a, b in zip(lo, hi))):
        for m, n in ((0, 1), (0, 2), (1, 2)):
            a, b, c, d = q, add(q, E[m]), add(q, E[n]), add(add(q, E[m]), E[n])
            if {a, b, c, d} <= R: out.append((frozenset({frozenset((a, b)), frozenset((c, d))}), frozenset({frozenset((a, c)), frozenset((b, d))})))
        cube = [add(q, v) for v in product((0, 1), repeat=3)]
        for v in product((0, 1), repeat=3):
            if v[0]: continue
            missing = {add(q, v), add(q, tuple(1-x for x in v))}; six = [x for x in cube if x not in missing]
            if not set(six) <= R: continue
            edges = [frozenset(p) for p in combinations(six, 2) if sum(abs(a-b) for a, b in zip(*p)) == 1]; pm = [frozenset(p) for p in combinations(edges, 3) if len(frozenset().union(*p)) == 6]; assert len(pm) == 2; out.append(tuple(pm))
    return out
