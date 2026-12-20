"""Whole-box CNF and support-only replay. Standard library, no solver."""
from itertools import combinations, product
from functools import lru_cache

import landscape


def edge(a, b):
    return (a, b) if a < b else (b, a)


def sides(c):
    return tuple(edge(c[i], c[i+1]) for i in range(0, len(c), 2))


def weight(e):
    (x, y, z), (_, _, h) = e
    if z == h:
        return 0, 0, 0
    return (1, 0, 0) if z % 2 else (0, -1, y)


def unpack(walk):
    """Recover the original dominoes by introducing them at first use."""
    start, now, used = set(), set(), set()
    for cycle in walk:
        c = tuple(map(tuple, cycle))
        assert len(set(c)) == len(c) in (4, 6)
        assert all(sum(abs(i-j) for i, j in zip(a, b)) == 1
                   for a, b in zip(c, c[1:] + c[:1]))
        if len(c) == 6:
            # Six vertices of a cube with the opposite pair missing.
            assert all(max(v)-min(v) == 1 and v.count(min(v)) == 3 for v in zip(*c))
        for d in sides(c):
            if d not in now:
                assert used.isdisjoint(d)
                start.add(d)
                used.update(d)
            else:
                now.remove(d)
        now.update(sides(c[1:] + c[:1]))
    assert now and min(p[2] for p in used) >= 0
    def score(t):
        return tuple(map(sum, zip(*(weight(e) for e in t))))
    return tuple(sorted(start)), tuple(x-y for x, y in zip(score(now), score(start)))


def radius(s):
    return (max(max(v)-min(v) for v in zip(*(p[:2] for d in s for p in d)))+1)//2


def normalize(walk):
    pts = [p for c in walk for p in c]
    x, y, z = map(min, zip(*pts))
    return tuple(tuple((a-x, b-y, h-z+z%2) for a, b, h in c) for c in walk)


def images(walk, row):
    """Keep the pairing of floors. For tied b recheck the row change after symmetry."""
    seen = set()
    for swap, sx, sy, sz in product((0, 1), (1, -1), (1, -1), (1, -1)):
        def f(x, y, z):
            return (sx*(y if swap else x), sy*(x if swap else y), z if sz == 1 else 1-z)
        w = normalize([[f(*p) for p in c] for c in walk])
        s, delta = unpack(w)
        if s not in seen and delta[:2+row] < (0,)*(2+row):
            seen.add(s)
            yield s


def placements(box, walk, row=False):
    for s in images(walk, row):
        mx, my, mz = map(max, zip(*(p for d in s for p in d)))
        for dx, dy, dz in product(range(box.a-mx), range(box.b-my), range(0, box.n-mz, 2)):
            def tr(p):
                return p[0]+dx, p[1]+dy, p[2]+dz
            yield tuple(-box.var[tr(p), tr(q)] for p, q in s)


class Box:
    def __init__(self, a, b, n):
        self.a, self.b, self.n = a, b, n
        assert n >= 4 and n % 2 == 0
        _, self.pos, _, squares, hexes = landscape.setup(a, b, n)
        at = {p: [] for p in self.pos}
        self.var = {}
        self.edges = [None]
        self.cross = []
        for p in at:
            for i in range(3):
                q = tuple(v+(i == j) for j, v in enumerate(p))
                if q in at:
                    k = len(self.edges)
                    self.var[p, q] = k
                    self.edges.append((p, q))
                    at[p].append(k)
                    at[q].append(k)
                    if weight((p, q))[0]:
                        self.cross.append(k)
        self.cnf = [self.cross]
        for vs in at.values():
            self.cnf.append(vs)
            self.cnf.extend((-i, -j) for i, j in combinations(vs, 2))
        self.moves = {}
        for c in squares + hexes:
            w = tuple(self.pos[i] for i in c)
            for u, v in ((w, w[1:]+w[:1]), (w[1:]+w[:1], w)):
                self.moves[self.mask(sides(u))] = self.mask(sides(v)), u
        self.chains()

    def mask(self, s):
        return sum(1 << self.var[d] for d in s)

    def chains(self):
        """Exclude alternating paths with available even-numbered edges."""
        top = len(self.edges)-1
        for z in range(1, self.n-1, 2):
            reach = {}
            for x, y in product(range(self.a), range(self.b)):
                top += 1
                reach[x, y] = top
                c = self.var[(x, y, z), (x, y, z+1)]
                self.cnf.append((-c, -top if (x+y)%2 else top))
            for (x, y), r in reach.items():
                if (x+y)%2:
                    continue
                for i, j in ((x+1,y), (x-1,y), (x,y+1), (x,y-1)):
                    if (i,j) not in reach:
                        continue
                    t = reach[i,j]
                    self.cnf.append((-r, t))
                    def choices(h, lo):
                        return [(self.var[edge((x,y,h), (i,j,h))],),
                                (self.var[(x,y,lo), (x,y,lo+1)], self.var[(i,j,lo), (i,j,lo+1)])]
                    for l, u in product(choices(z,z-1), choices(z+1,z+1)):
                        self.cnf.append((-t, r, *(-k for k in l+u)))

    def tiling(self, mask):
        idx = {p: i for i, p in enumerate(self.pos)}
        t = [-1]*len(idx)
        for k, d in enumerate(self.edges):
            if mask >> k & 1:
                i, j = map(idx.get, d)
                assert t[i] == t[j] == -1
                t[i], t[j] = j, i
        assert min(t) >= 0
        return tuple(t)


def clear_u(length, floor):
    # Cut off a corner with a trit until the two legs are one step apart.
    def a(i, z):
        return (i, 1, z)
    def p(i, z):
        return (i, 0, z)
    walk = []
    for i in range(length-1):
        z = (floor+i)%2
        walk.append((a(i,z), p(i,z), p(i,1-z), p(i+1,1-z), a(i+1,1-z), a(i+1,z)))
    i = length-1
    z = (floor+i)%2
    walk.append((a(i,z), p(i,z), p(i+1,z), a(i+1,z)))
    walk.append((p(i,z), p(i+1,z), p(i+1,1-z), p(i,1-z)))
    return tuple(walk)


@lru_cache(None)
def seeds(width, row=False):
    """Single improving moves, a trit then an improving move, the straight
    three-flip slide, and clear U's of every length."""
    out = []
    seen = []
    def take(w):
        w = normalize(w)
        s, d = unpack(w)
        assert d[:2+row] < (0,)*(2+row)
        if any(t <= set(s) for t in seen):
            return
        out.append(w)
        seen.extend(map(frozenset, images(w, row)))
    box = Box(4,4,4)
    gain = []
    for x, (y, c) in box.moves.items():
        if unpack([c])[1][:2] < (0,0):
            take([c])
            gain.append((x,c))
    for x, (y, c) in box.moves.items():
        if len(c) != 6:
            continue
        for g, u in gain:
            if g & y and set(c).isdisjoint(p for d in sides(u) if not box.mask([d]) & y for p in d):
                take([c,u])
    for i in range(1,width):
        for f in (0,1):
            take(clear_u(i,f))
    def v(x,z):
        return (x,0,z)
    take([(v(1,1),v(2,1),v(2,2),v(1,2)),
          (v(0,1),v(0,2),v(1,2),v(1,1)),
          (v(0,0),v(1,0),v(1,1),v(0,1))])
    return out


def initial(box, row=False):
    return box.cnf + [c for w in seeds(max(box.a, box.b), row) for c in placements(box,w,row)]


# The finite proof also works without this case. Keep its clause numbering.
N4_BEND = (((1,0,1),(1,1,1),(1,1,2),(1,0,2)),
           ((0,0,1),(0,0,2),(1,0,2),(1,0,1)),
           ((0,0,0),(1,0,0),(1,0,1),(0,0,1)))
