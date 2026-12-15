# Push property for every planar target, for classes given as states (lines "COUNTEREXAMPLE [...]" in a file).
# Pushes at every interior corner come from the local criterion (Proposition 8); the property holds iff
# no planar G satisfies G >= H where H can be lowered, G <= H where H can be raised, G = H on the boundary.
# usage: python pushprop.py L M file
import sys, ast, heapq
from classenum import to_tiling
from classlocal import Model
from steep_random import pushes_at

def planar_dist(L, M):
    W = L + 1; nc = W * (M + 1); INF = 10**9
    adj = [[] for _ in range(nc)]
    for j in range(M + 1):
        for i in range(L + 1):
            c = i + W * j
            if i < L:
                al = (i + j) % 2 == 0
                adj[c].append((c + 1, 1 if al else 3)); adj[c + 1].append((c, 3 if al else 1))
            if j < M:
                al = (i + j + 1) % 2 == 0
                adj[c].append((c + W, 1 if al else 3)); adj[c + W].append((c, 3 if al else 1))
    D = []
    for a in range(nc):
        d = [INF] * nc; d[a] = 0; pq = [(0, a)]
        while pq:
            du, u = heapq.heappop(pq)
            if du > d[u]: continue
            for v, w in adj[u]:
                if du + w < d[v]: d[v] = du + w; heapq.heappush(pq, (d[v], v))
        D.append(d)
    return D   # D[a][b] = max G(b) - G(a)

def push_property(model, D, state):
    L, M = model.L, model.M; W = L + 1
    p = to_tiling(L, M, state); q = model.clean(p); ss = model.single_strands(q); h = model.box.height(q)
    bd = [c for c in range(len(h)) if c % W in (0, L) or c // W in (0, M)]
    low, up = list(bd), list(bd)
    for j in range(1, M):
        for i in range(1, L):
            f = pushes_at(model, q, ss, h, i, j)
            if -1 in f: low.append(i + W * j)
            if 1 in f: up.append(i + W * j)
    bds = set(bd)
    for a in low:
        for b in up:
            if a in bds and b in bds: continue
            if h[a] - h[b] > D[b][a]: return True, (a, b)
    return False, None

if __name__ == "__main__":
    L, M = int(sys.argv[1]), int(sys.argv[2])
    model = Model(L, M); D = planar_dist(L, M)
    n = ok = 0
    for line in open(sys.argv[3]):
        if not line.startswith("COUNTEREXAMPLE"): continue
        state = ast.literal_eval(line[len("COUNTEREXAMPLE "):])
        n += 1
        res, pair = push_property(model, D, state)
        ok += res
        if not res: print("PUSH PROPERTY FAILS for", state, flush=True)
    print(L, M, "classes checked", n, "push property holds", ok)
