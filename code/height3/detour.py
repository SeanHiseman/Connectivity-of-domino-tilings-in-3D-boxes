# Window detour test for height-3 boxes.
# Given a tiling of L x M x 3 (as printed by h3rs: floors with symbols ><ns^v) and a corner (i,j) with sign,
# search over tilings reachable by moves supported inside the window of sites with
# |x - (i - 0.5)| <= r + 0.5 and |y - (j - 0.5)| <= r + 0.5, for one whose height function equals
# H + 4*sign at (i,j) and agrees elsewhere.
import sys
from collections import deque

def parse(L, M, floors):
    # floors: list of 3 lists of M strings (top row first, i.e. y = M-1 .. 0)
    N = L * M * 3
    idx = lambda x, y, z: x + L * (y + M * z)
    p = [-1] * N
    for z in range(3):
        rows = floors[z]
        for r, row in enumerate(rows):
            y = M - 1 - r
            for x, ch in enumerate(row):
                i = idx(x, y, z)
                d = {'>': (1, 0, 0), '<': (-1, 0, 0), 'n': (0, 1, 0), 's': (0, -1, 0), '^': (0, 0, 1), 'v': (0, 0, -1)}[ch]
                p[i] = idx(x + d[0], y + d[1], z + d[2])
    for i in range(N):
        assert p[p[i]] == i
    return p

class Box:
    def __init__(self, L, M):
        self.L, self.M = L, M
        self.N = L * M * 3
        self.co = [(i % L, (i // L) % M, i // (L * M)) for i in range(self.N)]
        self.nb = []
        for i in range(self.N):
            x, y, z = self.co[i]
            out = []
            for dx, dy, dz in ((1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)):
                a, b, c = x + dx, y + dy, z + dz
                if 0 <= a < L and 0 <= b < M and 0 <= c < 3:
                    out.append(a + L * (b + M * c))
            self.nb.append(out)

    def cycles_in(self, cells):
        cells = set(cells)
        cyc = []
        def rec(s, path):
            last = path[-1]
            for w in self.nb[last]:
                if w not in cells:
                    continue
                if w == s and len(path) in (4, 6) and path[1] < path[-1]:
                    cyc.append(tuple(path))
                if w > s and len(path) < 6 and w not in path:
                    path.append(w); rec(s, path); path.pop()
        for s in sorted(cells):
            rec(s, [s])
        return cyc

    def height(self, p):
        L, M = self.L, self.M
        mv = {}
        for i in range(self.N):
            j = p[i]
            if j > i:
                (x, y, z), (a, b, c) = self.co[i], self.co[j]
                if z == c:
                    key = (x, y, 0 if a > x else 1)
                    mv[key] = mv.get(key, 0) + (-1 if z == 1 else 1)
        W = L + 1
        h = [0] * (W * (M + 1))
        for i in range(L + 1):
            if i > 0:
                h[i] = h[i - 1] + (1 if (i - 1) % 2 == 0 else -1)
            for j in range(1, M + 1):
                mm = mv.get((i - 1, j - 1, 0), 0) if 1 <= i < L else 0
                d = 1 - 4 * mm
                h[i + W * j] = h[i + W * (j - 1)] + (d if (i + j) % 2 == 0 else -d)
        return h

def apply(p, c, sh):
    k = len(c)
    for i in range(k // 2):
        if p[c[(sh + 2 * i) % k]] != c[(sh + 2 * i + 1) % k]:
            return None
    q = list(p)
    for i in range(k // 2):
        a = c[(sh + 2 * i + 1) % k]; b = c[(sh + 2 * i + 2) % k]
        q[a] = b; q[b] = a
    return tuple(q)

def detour(box, p, ci, cj, sign, r, cap=2000000):
    L, M = box.L, box.M
    xs = [x for x in range(L) if abs(x - (ci - 0.5)) <= r + 0.5]
    ys = [y for y in range(M) if abs(y - (cj - 0.5)) <= r + 0.5]
    cells = [x + L * (y + M * z) for x in xs for y in ys for z in range(3)]
    cyc = box.cycles_in(cells)
    h = box.height(p)
    W = L + 1
    target = list(h); target[ci + W * cj] += 4 * sign
    start = tuple(p)
    seen = {start: None}
    dq = deque([start])
    while dq:
        t = dq.popleft()
        for c in cyc:
            for sh in (0, 1):
                u = apply(t, c, sh)
                if u is None or u in seen:
                    continue
                seen[u] = t
                if box.height(u) == target:
                    # reconstruct length
                    ln = 0; v = u
                    while seen[v] is not None:
                        v = seen[v]; ln += 1
                    return ln, len(seen)
                dq.append(u)
        if len(seen) > cap:
            return None, len(seen)
    return None, len(seen)

if __name__ == "__main__":
    # usage: python detour.py file_with_example L M i j sign rmax
    path, L, M, ci, cj, sign, rmax = sys.argv[1], *map(int, sys.argv[2:8])
    lines = [ln.strip() for ln in open(path) if ln.strip()]
    floors = []
    k = 0
    while k < len(lines):
        if lines[k].startswith('floor'):
            floors.append(lines[k + 1:k + 1 + M]); k += 1 + M
        else:
            k += 1
    box = Box(L, M)
    p = parse(L, M, floors)
    for r in range(0, rmax + 1):
        res = detour(box, p, ci, cj, sign, r)
        print("radius", r, "result (moves, states explored):", res)
        if res[0] is not None:
            break
