# Independent check of cut-free classes with no middle-floor witness: a search over all tilings of each
# class tests for cuts, finds every push, tests every steep edge and the push property for every target.
# usage: python check38.py L M [file]   (classes from the COUNTEREXAMPLE lines of file, else enumerated)
import sys, ast
from collections import deque
from classenum import enum_classes, to_tiling
from classlocal import Model
from fastLL import make_checker
from steep_random import mvals, class_has_cut, dual, pushes_at
from random_test import has_cut
from detour import apply

L, M = int(sys.argv[1]), int(sys.argv[2])
model = Model(L, M); box = model.box
check = make_checker(L, M)
W = L + 1
found = []
def cb(state):
    nf, nw, nb, _, _ = check(state)
    if nf == 0 or nw: return
    p = to_tiling(L, M, state); q = model.clean(p)
    if class_has_cut(model, q, mvals(model, q), model.single_strands(q)): return
    found.append((list(state), q))
if len(sys.argv) > 3:
    for line in open(sys.argv[3]):
        if line.startswith("COUNTEREXAMPLE"): cb(ast.literal_eval(line[len("COUNTEREXAMPLE "):]))
else:
    enum_classes(L, M, cb)
print("cut-free classes without a middle-floor witness:", len(found))

# H-preserving moves = cycles whose switch leaves H unchanged
def class_bfs(q):
    h = box.height(q); start = tuple(q)
    seen = {start}; dq = deque([start]); cut = False; pushes = set()
    while dq:
        t = dq.popleft()
        if has_cut(box, list(t)): cut = True
        for cy in model.allcyc:
            for sh in (0, 1):
                u = apply(t, cy, sh)
                if u is None: continue
                h2 = box.height(u)
                d = [k for k in range(len(h)) if h2[k] != h[k]]
                if not d:
                    if u not in seen: seen.add(u); dq.append(u)
                elif len(d) == 1:
                    pushes.add((d[0], 1 if h2[d[0]] > h[d[0]] else -1))
    return len(seen), cut, pushes, h

arrow = {0: '>', 1: '^', 2: '<', 3: 'v', None: '.'}
for n, (state, q) in enumerate(found):
    size, cut, pushes, h = class_bfs(q)
    m = mvals(model, q)
    # all steep edges, brute-force witness test from the class push set
    def can(c, sg):
        i, j = c % W, c // W
        return i in (0, L) or j in (0, M) or (c, sg) in pushes
    wit = []
    for e, v in m.items():
        if v in (-1, 2):
            c1, c2 = dual(e, W); hi, lo = (c1, c2) if h[c1] > h[c2] else (c2, c1)
            if can(hi, -1) and can(lo, 1): wit.append((e, v))
    # push property for every planar target: infeasibility of the box constraints (Section 5 argument)
    interior = [c for c in range(len(h)) if 0 < c % W < L and 0 < c // W < M]
    bd = [c for c in range(len(h)) if c not in interior]
    lower = [c for c in bd] + [c for c in interior if (c, -1) in pushes]   # G >= H here
    upper = [c for c in bd] + [c for c in interior if (c, 1) in pushes]    # G <= H here
    # planar distance d(a,b) = max G(b) - G(a)
    import itertools
    nc = len(h); INF = 10**9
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
    def dist_from(a):
        d = [INF] * nc; d[a] = 0; ch = True
        while ch:
            ch = False
            for u in range(nc):
                if d[u] < INF:
                    for v, w in adj[u]:
                        if d[u] + w < d[v]: d[v] = d[u] + w; ch = True
        return d
    infeasible = any(h[a] - h[b] > dist_from(b)[a] for a in lower for b in upper if not (a in bd and b in bd))
    print("class %d: size %d, BFS finds a cut: %s, steep-edge witnesses (any m): %s, push property for every target: %s"
          % (n, size, cut, wit, infeasible))
    if n < 2:
        for y in range(M - 1, -1, -1):
            row = []
            for x in range(L):
                st = state[x + L * y]
                ds = (st[1], st[2], st[3]) if st[0] == 'C' else ((st[1], None, None) if st[0] == 'U' else (None, None, st[1]))
                row.append(st[0] + ''.join(arrow[d] for d in ds))
            print('   ' + ' '.join(row))
        for j in range(M, -1, -1):
            print('   ' + ''.join('%4d' % h[i + W * j] for i in range(W)))
