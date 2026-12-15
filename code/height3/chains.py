# Steep chains: directed paths of steep edges, from upper end to lower end.  A chain is a witness if its
# top corner is on the boundary or can be lowered and its bottom corner is on the boundary or can be raised.
# chain_witness(model, state) returns (top, bottom, length) of a shortest witness chain, or None.
# usage: python chains.py L M file      (classes from the COUNTEREXAMPLE lines of file)
import sys, ast
from collections import deque
from classenum import to_tiling
from classlocal import Model
from steep_random import mvals, dual, pushes_at

def chain_witness(model, state):
    L, M = model.L, model.M; W = L + 1
    q = model.clean(to_tiling(L, M, state)); ss = model.single_strands(q); h = model.box.height(q)
    down = {}
    for e, v in mvals(model, q).items():
        if v in (-1, 2):
            c1, c2 = dual(e, W)
            hi, lo = (c1, c2) if h[c1] > h[c2] else (c2, c1)
            down.setdefault(hi, []).append(lo)
    def can(c, sg):
        i, j = c % W, c // W
        return i in (0, L) or j in (0, M) or sg in pushes_at(model, q, ss, h, i, j)
    tops = [c for c in down if can(c, -1)]
    best = None
    for t in tops:                      # breadth-first search down the steep edges
        dist = {t: 0}; dq = deque([t])
        while dq:
            u = dq.popleft()
            if u != t and can(u, 1):
                if best is None or dist[u] < best[2]: best = ((t % W, t // W), (u % W, u // W), dist[u])
                break
            for v in down.get(u, ()):
                if v not in dist: dist[v] = dist[u] + 1; dq.append(v)
    return best

if __name__ == "__main__":
    L, M = int(sys.argv[1]), int(sys.argv[2]); model = Model(L, M)
    n = ok = 0
    for line in open(sys.argv[3]):
        if not line.startswith("COUNTEREXAMPLE"): continue
        n += 1
        b = chain_witness(model, ast.literal_eval(line[len("COUNTEREXAMPLE "):]))
        ok += b is not None
        print(b)
    print(L, M, "classes", n, "with a witness chain", ok)
