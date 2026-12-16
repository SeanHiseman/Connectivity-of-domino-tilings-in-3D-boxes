"""Regions where one cell c has two possible partners that no single move joins while the earlier cells stay fixed (failures.txt: t, remaining cells C,
unused cells H of layer t-1, c).  Put the earlier cells back and look for a path of links that turns c.   usage: python escape.py [limit]
The earlier cells are chosen twice: at random, and with as few as possible in the corner sector of c that contains the blocking triangle."""
import sys, ast, heapq, random
from collections import Counter
from layers import World, solve, minus, plus
limit = int(sys.argv[1]) if len(sys.argv) > 1 else 3000; rnd = random.Random(1); worlds = {}; st = Counter(); regions = set()
def hops(W, M):
    unused = W.all & ~W.bits(M.values())
    for x, y in M.items():
        i = next(m for m in range(3) if minus(x, m) == y)
        for j in range(3):
            z = minus(x, j)
            if j != i and x[j] and unused >> W.idx[z] & 1 and W.above((unused | 1 << W.idx[y]) & ~(1 << W.idx[z])) is not None and W.link(unused | 1 << W.idx[y], x, min(i, j), max(i, j)): yield {**M, x: z}
    cells = sorted(M)
    for h in W.hexagons(cells):
        for s in (1, 2):
            if all(M[cells[h[m]]] == minus(cells[h[m]], (m+s) % 3) for m in range(3)): yield {**M, **{cells[h[m]]: minus(cells[h[m]], (m+3-s) % 3) for m in range(3)}}
def path(W, M1, M2):
    key = lambda M: tuple(sorted(M.items())); dist = lambda M: sum(M[x] != M2[x] for x in M); seen = {key(M1): None}; heap = [(dist(M1), 0, 0, key(M1))]; tick = 0
    for _ in range(limit):
        if not heap: return None
        d, depth, _n, k = heapq.heappop(heap)
        if d == 0:
            n = 0
            while seen[k] is not None: k = seen[k]; n += 1
            return n
        for N in hops(W, dict(k)):
            q = key(N)
            if q not in seen: seen[q] = k; tick += 1; heapq.heappush(heap, (dist(N), depth+1, tick, q))
    return None
for line in open('failures.txt'):
    t, C, H, c = ast.literal_eval(line); W = worlds.setdefault(t, World(t)); C, H = set(C), set(H); B, V = W.black | H, W.white | C; T = solve(B, V); assert T
    dirs = [m for m in range(3) if c[m] and minus(c, m) in H and solve(B-{minus(c, m)}, V-{c}, T) is not None]
    for i, j in [(a, b) for a in dirs for b in dirs if a < b]:
        k = 3-i-j; d, g, p = minus(c, i), minus(c, j), minus(minus(c, i), j); q = plus(p, k); u, v = plus(q, j), plus(q, i); h, b = minus(g, k), minus(d, k)
        single = solve(B-{d, g}, V-{c, p}, T) is not None or (c[k] and solve(B-{d, g, minus(p, k)}, V-{c, h, b}, T) is not None) or (q in H and {u, v} <= C and solve(B-{d, g, q}, V-{c, u, v}, T) is not None)
        if single: continue
        regions.add((t, tuple(sorted(C)), tuple(sorted(H)), c)); inside = lambda x: x[i] <= c[i] and x[j] <= c[j]
        for mode in ('random', 'worst'):
            low = [x for x in W.top if x not in C]; rnd.shuffle(low); holes = [x for x in W.L if x not in H]; rnd.shuffle(holes); pm = {}
            def put(y, seen, ok):
                for x in low:
                    if x not in seen and ok(x) and any(minus(x, m) == y for m in range(3)):
                        seen.add(x)
                        if x not in pm or put(pm[x], seen, ok): pm[x] = y; return True
                return False
            late = holes if mode == 'random' else [y for y in holes if not put(y, set(), lambda x: not inside(x))]; assert all(put(y, set(), lambda x: True) for y in late)
            ends = []
            for m in (i, j): S = solve(B-{minus(c, m)}, V-{c}, T); ends.append({**{x: S[x] for x in C if x != c}, c: minus(c, m), **pm})
            st[mode, 'moves', path(W, *ends)] += 1
print('regions without a single move', len(regions), *(f'\n  {a}: {b}' for a, b in sorted(st.items(), key=str)))
