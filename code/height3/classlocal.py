# Local push criterion for height classes of L x M x 3, and its check against exhaustive BFS.
#
# A height class is the set of tilings joined by moves that keep H.  Claim: a corner p can be
# pushed (by +-4, alone) from some member of the class iff it can be pushed by a flip or trit
# in the column over Q_p from a member obtained from one clean representative by
#   - choosing the floor of each single-edge strand that has an end in Q_p (slides), and
#   - fusing pairs of adjacent sites of Q_p that are both W (vertical 0-1) or both U (vertical 1-2).
import sys
from itertools import product
from detour import Box, apply

def enum_tilings(L, M):
    N = L * M * 3
    idx = lambda x, y, z: x + L * (y + M * z)
    p = [-1] * N
    out = []
    def rec(i):
        while i < N and p[i] != -1:
            i += 1
        if i == N:
            out.append(tuple(p)); return
        x, y, z = i % L, (i // L) % M, i // (L * M)
        for (a, b, c) in ((x + 1, y, z), (x, y + 1, z), (x, y, z + 1)):
            if a < L and b < M and c < 3:
                j = idx(a, b, c)
                if p[j] == -1:
                    p[i] = j; p[j] = i
                    rec(i + 1)
                    p[i] = -1; p[j] = -1
    rec(0)
    return out

class Model:
    def __init__(self, L, M):
        self.L, self.M = L, M
        self.box = Box(L, M)
        self.allcyc = self.box.cycles_in(range(self.box.N))
        self.colcyc = {}
        for i in range(1, L):
            for j in range(1, M):
                cells = [x + L * (y + M * z) for x in (i - 1, i) for y in (j - 1, j) for z in range(3)]
                self.colcyc[(i, j)] = self.box.cycles_in(cells)

    def idx(self, x, y, z):
        return x + self.L * (y + self.M * z)

    def clean(self, p):
        p = list(p)
        L, M = self.L, self.M
        changed = True
        while changed:
            changed = False
            for x in range(L):
                for y in range(M):
                    for (a, b) in ((x + 1, y), (x, y + 1)):
                        if a >= L or b >= M:
                            continue
                        on = [p[self.idx(x, y, z)] == self.idx(a, b, z) for z in range(3)]
                        for z in (0, 1):
                            if on[z] and on[z + 1]:
                                for (u, v) in ((x, y), (a, b)):
                                    c0, c1 = self.idx(u, v, z), self.idx(u, v, z + 1)
                                    p[c0] = c1; p[c1] = c0
                                changed = True
                                break
        return p

    def site_type(self, p, x, y):
        c1 = self.idx(x, y, 1)
        q = p[c1]
        if q == self.idx(x, y, 0): return 'W'
        if q == self.idx(x, y, 2): return 'U'
        return 'C'

    def single_strands(self, p):
        # map site -> other end, for single-edge strands (edge on floor 0 between two U, or floor 2 between two W)
        L, M = self.L, self.M
        res = {}
        for x in range(L):
            for y in range(M):
                t = self.site_type(p, x, y)
                if t == 'C': continue
                z = 0 if t == 'U' else 2
                q = p[self.idx(x, y, z)]
                a, b = q % L, (q // L) % M
                if self.site_type(p, a, b) == t:
                    res[(x, y)] = (a, b)
        return res

    def slide(self, p, s, t):
        # move the single-edge strand st to the other outer floor
        p = list(p)
        typ = self.site_type(p, *s)
        if typ == 'U':   # edge on floor 0, verticals 1-2  ->  edge on floor 2, verticals 0-1
            ze, zv = 2, (0, 1)
        else:
            ze, zv = 0, (1, 2)
        for (u, v) in (s, t):
            a, b = self.idx(u, v, zv[0]), self.idx(u, v, zv[1])
            p[a] = b; p[b] = a
        a, b = self.idx(*s, ze), self.idx(*t, ze)
        p[a] = b; p[b] = a
        return p

    def fuse(self, p, s, t):
        p = list(p)
        typ = self.site_type(p, *s)
        zs = (0, 1) if typ == 'W' else (1, 2)
        for z in zs:
            a, b = self.idx(*s, z), self.idx(*t, z)
            p[a] = b; p[b] = a
        return p

    def local_pushes(self, p, i, j, h=None):
        box = self.box
        if h is None: h = box.height(p)
        W = self.L + 1
        c = i + W * j
        q0 = self.clean(p)
        ss = self.single_strands(q0)
        Q = [(i - 1, j - 1), (i, j - 1), (i, j), (i - 1, j)]
        strands = []
        for s in Q:
            if s in ss:
                e = frozenset((s, ss[s]))
                if e not in strands: strands.append(e)
        sides = [(Q[k], Q[(k + 1) % 4]) for k in range(4)]
        found = set()
        for choice in product((0, 1), repeat=len(strands)):
            q = q0
            for e, ch in zip(strands, choice):
                if ch:
                    s, t = tuple(e)
                    q = self.slide(q, s, t)
            # fusion subsets: sides are a 4-cycle; matchings: {}, single sides, two opposite sides
            fus = [[]] + [[k] for k in range(4)] + [[0, 2], [1, 3]]
            for F in fus:
                r = q; ok = True
                for k in F:
                    s, t = sides[k]
                    ts, tt = self.site_type(r, *s), self.site_type(r, *t)
                    if ts == tt and ts in 'UW':
                        r = self.fuse(r, s, t)
                    else:
                        ok = False; break
                if not ok: continue
                for cy in self.colcyc[(i, j)]:
                    for sh in (0, 1):
                        u = apply(r, cy, sh)
                        if u is None: continue
                        h2 = box.height(u)
                        d = [k for k in range(len(h)) if h2[k] != h[k]]
                        if d == [c]:
                            found.add(1 if h2[c] > h[c] else -1)
                        else:
                            assert d == [] or len(d) == 2, (d, c)
        return found

def bfs_classes(model, tilings):
    box = model.box
    index = {t: k for k, t in enumerate(tilings)}
    seen = [False] * len(tilings)
    classes = []
    for s0 in range(len(tilings)):
        if seen[s0]: continue
        seen[s0] = True
        h = box.height(tilings[s0])
        stack = [s0]; members = []; pushes = set()
        while stack:
            k = stack.pop(); members.append(k)
            t = tilings[k]
            for cy in model.allcyc:
                for sh in (0, 1):
                    u = apply(t, cy, sh)
                    if u is None: continue
                    h2 = box.height(u)
                    d = [i for i in range(len(h)) if h2[i] != h[i]]
                    if not d:
                        kk = index[u]
                        if not seen[kk]:
                            seen[kk] = True; stack.append(kk)
                    elif len(d) == 1:
                        pushes.add((d[0], 1 if h2[d[0]] > h[d[0]] else -1))
        classes.append((s0, members, pushes))
    return classes

if __name__ == "__main__":
    L, M = int(sys.argv[1]), int(sys.argv[2])
    model = Model(L, M)
    tilings = enum_tilings(L, M)
    print("tilings", len(tilings), flush=True)
    classes = bfs_classes(model, tilings)
    print("classes", len(classes), flush=True)
    W = L + 1
    bad = 0
    for (s0, members, pushes) in classes:
        p = tilings[s0]
        h = model.box.height(p)
        loc = set()
        for i in range(1, L):
            for j in range(1, M):
                for sg in model.local_pushes(p, i, j, h):
                    loc.add((i + W * j, sg))
        if loc != pushes:
            bad += 1
            if bad <= 5:
                print("MISMATCH class of", s0, "size", len(members), "bfs-only", sorted(pushes - loc), "local-only", sorted(loc - pushes))
    print("classes checked", len(classes), "mismatches", bad)
