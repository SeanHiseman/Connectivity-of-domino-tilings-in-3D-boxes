# All-central classes: three planar tilings T0, T1, T2 of an L x M board, T1 sharing no domino with T0 or
# T2.  Such a class is a single tiling whose only moves are flips inside one floor.  H = h0 - h1 + h2.
# A corner can be lowered if T0 or T2 has a flippable local maximum there or T1 a flippable local minimum.
# witness_pairs() counts the witness pairs of Section 6.
import numpy as np
import heapq

class Board:
    def __init__(self, L, M):
        self.L, self.M = L, M
        W = L + 1; self.W = W; nc = W * (M + 1); self.nc = nc
        # steps between corners: (p, q, site-edge, sign) with H(q) - H(p) = sign * (1 - 4 m(e))
        self.steps = []
        site = lambda x, y: x + L * y
        for j in range(M + 1):
            for i in range(L + 1):
                p = i + W * j
                if i < L:   # east step along y = j, left site (i, j), right site (i, j - 1)
                    e = (site(i, j - 1), site(i, j)) if 0 < j < M else None
                    sign = 1 if (i + j) % 2 == 0 else -1
                    self.steps.append((p, p + 1, e, sign))
                if j < M:   # north step along x = i, left site (i - 1, j), right site (i, j)
                    e = (site(i - 1, j), site(i, j)) if 0 < i < L else None
                    sign = 1 if (i - 1 + j) % 2 == 0 else -1
                    self.steps.append((p, p + W, e, sign))
        adj = [[] for _ in range(nc)]
        for p, q, e, s in self.steps:
            adj[p].append((q, 1 if s > 0 else 3)); adj[q].append((p, 3 if s > 0 else 1))
        self.adj = adj
        D = np.zeros((nc, nc), dtype=np.int64)
        for a in range(nc):
            d = [10**9] * nc; d[a] = 0; pq = [(0, a)]
            while pq:
                du, u = heapq.heappop(pq)
                if du > d[u]: continue
                for v, w in adj[u]:
                    if du + w < d[v]: d[v] = du + w; heapq.heappush(pq, (d[v], v))
            D[a] = d
        self.D = D                       # D[b, a] = largest planar G(a) - G(b)
        self.bd = np.array([(c % W in (0, L)) or (c // W in (0, M)) for c in range(nc)])
        # order of steps for a spanning tree: BFS from corner 0
        order, seen, dq = [], {0}, [0]
        nbr = [[] for _ in range(nc)]
        for k, (p, q, e, s) in enumerate(self.steps):
            nbr[p].append((q, k, 1)); nbr[q].append((p, k, -1))
        while dq:
            u = dq.pop(0)
            for v, k, d in nbr[u]:
                if v not in seen: seen.add(v); dq.append(v); order.append((u, v, k, d))
        self.tree = order
        # flippable squares: corner p interior, sites a=(i-1,j-1) b=(i,j-1) c=(i-1,j) d=(i,j)
        self.squares = [(i + W * j, site(i - 1, j - 1), site(i, j - 1), site(i - 1, j), site(i, j))
                        for j in range(1, M) for i in range(1, L)]

    def height(self, part):
        """part[s] = partner of site s in a perfect matching; m = 1 on its edges."""
        h = [0] * self.nc
        for u, v, k, d in self.tree:
            p, q, e, s = self.steps[k]
            m = 1 if (e is not None and part[e[0]] == e[1]) else 0
            h[v] = h[u] + d * s * (1 - 4 * m)
        return h

    def flips(self, part, h):
        """corners where the tiling is flippable, with +1 if the flip raises h, -1 if it lowers h."""
        out = {}
        W = self.W
        for p, a, b, c, d in self.squares:
            if (part[a] == b and part[c] == d) or (part[a] == c and part[b] == d):
                out[p] = -1 if h[p] > h[p + 1] else 1
        return out

def classify(B, T):
    """T = (part0, part1, part2).  Returns H, lowerable mask, raisable mask (boundary counts as both)."""
    hs = [B.height(t) for t in T]
    H = np.array(hs[0]) - np.array(hs[1]) + np.array(hs[2])
    low = B.bd.copy(); up = B.bd.copy()
    for z, t in enumerate(T):
        sg = -1 if z == 1 else 1
        for p, f in B.flips(t, hs[z]).items():
            if f * sg < 0: low[p] = True
            else: up[p] = True
    return H, low, up

def witness_pairs(B, H, low, up):
    viol = (H[:, None] - H[None, :]) > B.D.T            # viol[a, b]: H(a) - H(b) > D[b, a]
    ok = viol & low[:, None] & up[None, :] & ~(B.bd[:, None] & B.bd[None, :])
    return int(ok.sum())

def min_pair_dist(B, H, low, up):
    viol = (H[:, None] - H[None, :]) > B.D.T
    ok = viol & low[:, None] & up[None, :] & ~(B.bd[:, None] & B.bd[None, :])
    a, b = np.nonzero(ok)
    if len(a) == 0: return None
    W = B.W
    return int(min(abs(x % W - y % W) + abs(x // W - y // W) for x, y in zip(a, b)))
