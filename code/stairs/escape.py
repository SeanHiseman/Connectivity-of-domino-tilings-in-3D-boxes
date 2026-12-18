# Dead states of the peeling: put the peeled cells back (they are only partners again, no longer fixed) and look for a path of single moves from c-d to c-g.
# A state is the matching M of the whole layer C into layer t-1.  Moves: one cell changes its partner by a flip or trit that exists in some tiling above
# (links a, b of bad_states.analyse with all other cells fixed), or three cells of a hexagon turn (a trit).  The layers above are connected by induction.
# Best-first search on the number of cells whose partner differs from the goal.   usage: python escape.py t "C cells" "H cells" maxnodes
import sys, ast, heapq, random
sys.argv, args = [sys.argv[0], sys.argv[1], '0', '1', '1'], sys.argv
from bad_states import *
def minus(u, m): return tuple(v-(n == m) for n, v in enumerate(u))
def hops(M, start):
    """all single moves from the matching M (dict cell -> partner)"""
    P = set(L)-set(M.values())
    for x in M:
        H = P | {M[x]}; mt = dict(start); mt[x] = M[x]; dirs, links, ok = analyse({x}, H, mt, x); now = next(m for m in range(3) if minus(x, m) == M[x])
        for (i, j), l in links.items():
            if l and now in (i, j): yield {**M, x: minus(x, i+j-now)}
    for x in M:
        for i, j in ((0, 1), (0, 2), (1, 2)):  # hexagon around q = x + e_k: cells q-e_0, q-e_1, q-e_2
            k = 3-i-j
        q = tuple(v+(n == 0) for n, v in enumerate(x)); tri = [minus(q, m) for m in range(3)]
        if all(y in M for y in tri):
            for s in (1, 2):
                if all(M[tri[m]] == minus(tri[m], (m+s) % 3) for m in range(3)): yield {**M, **{tri[m]: minus(tri[m], (m+3-s) % 3) for m in range(3)}}
def start_mate(M): return solve(BK | (set(L)-set(M.values())), WU)
def search(M1, M2, cap):
    k = lambda M: tuple(sorted(M.items())); dist = lambda M: sum(M[x] != M2[x] for x in M); seen = {k(M1): None}; heap = [(dist(M1), 0, 0, k(M1))]; n = 0; tick = 0
    while heap and n < cap:
        d, depth, _, key = heapq.heappop(heap); M = dict(key); n += 1
        if d == 0:
            path = []; q = key
            while q is not None: path.append(dict(q)); q = seen[q]
            return path[::-1], n
        for N in hops(M, start_mate(M)):
            q = k(N)
            if q not in seen: seen[q] = key; tick += 1; heapq.heappush(heap, (dist(N), depth+1, tick+rnd.random(), q))
    return None, n
if __name__ == '__main__':
    C, H, cap = set(ast.literal_eval(args[2])), set(ast.literal_eval(args[3])), int(args[4]); M = solve(BK | H, WU | C); assert M, 'no tiling'
    holes = set(L)-H
    for trial in range(6):
        pm = {}
        def hm(v, vis):
            ds = [u for u in down(v) if u in set(LT) and u not in C]; rnd.shuffle(ds)
            for u in ds:
                if u not in vis:
                    vis.add(u)
                    if u not in pm or hm(pm[u], vis): pm[u] = v; return True
            return False
        hs = list(holes); rnd.shuffle(hs); assert all(hm(v, set()) for v in hs), 'holes not reachable'
        for c in sorted(C):
            dirs, links, ok = analyse(C, H, M, c)
            if ok: continue
            ends = []
            for m in dirs:
                S = solve(BK | H-{minus(c, m)}, (WU | C)-{c}, M); ends.append({**{x: S[x] for x in C if x != c}, c: minus(c, m), **pm})
            path, n = search(ends[0], ends[1], cap); print('t', t, 'layer cells', len(ends[0]), 'c', c, 'dirs', dirs, 'PATH with', len(path)-1 if path else None, 'moves; searched', n, flush=True)
            if path:
                for a, b in zip(path, path[1:]): print('     ', [(x, a[x], '->', b[x]) for x in a if a[x] != b[x]])
            break
