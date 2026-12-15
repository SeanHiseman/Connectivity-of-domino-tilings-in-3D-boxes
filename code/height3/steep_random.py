# Random test of the steep-edge lemma on large L x M x 3 boxes, using the exact local push criterion.
# usage: python steep_random.py L M samples seed
import sys, random
from collections import Counter
from detour import Box, apply
from random_test import straight
from classlocal import Model

def mvals(model, q):
    L, M = model.L, model.M
    m = {}
    for x in range(L):
        for y in range(M):
            for (a, b) in ((x + 1, y), (x, y + 1)):
                if a < L and b < M:
                    v = 0
                    for z in range(3):
                        if q[model.idx(x, y, z)] == model.idx(a, b, z):
                            v += -1 if z == 1 else 1
                    m[((x, y), (a, b))] = v
    return m

def dual(e, W):
    (x, y), (a, b) = e
    if a == x + 1:   # vertical segment at x+1 from y to y+1
        return (x + 1) + W * y, (x + 1) + W * (y + 1)
    return x + W * (y + 1), (x + 1) + W * (y + 1)

def perfect_matching(nodes, L):
    # bipartite grid matching by augmenting paths; nodes: set of sites
    black = [v for v in nodes if (v[0] + v[1]) % 2 == 0]
    if 2 * len(black) != len(nodes): return False
    match = {}
    def nbrs(v):
        x, y = v
        for w in ((x + 1, y), (x - 1, y), (x, y + 1), (x, y - 1)):
            if w in nodes: yield w
    def aug(v, seen):
        for w in nbrs(v):
            if w in seen: continue
            seen.add(w)
            if w not in match or aug(match[w], seen):
                match[w] = v; return True
        return False
    for v in black:
        if not aug(v, set()): return False
    return True

def class_has_cut(model, q, m, ss):
    L, M = model.L, model.M
    for c in range(1, L):
        if all(m[((c - 1, y), (c, y))] == 0 for y in range(M)): return True
    for c in range(1, M):
        if all(m[((x, c - 1), (x, c))] == 0 for x in range(L)): return True
    for t in 'WU':
        nodes = set(ss.keys())
        for x in range(L):
            for y in range(M):
                if model.site_type(q, x, y) == t and (x, y) not in ss:
                    nodes.add((x, y))
        if perfect_matching(nodes, L): return True
    return False

def pushes_at(model, q0, ss, h, i, j):
    # same as Model.local_pushes but with the clean representative and single strands precomputed
    box = model.box
    W = model.L + 1
    c = i + W * j
    Q = [(i - 1, j - 1), (i, j - 1), (i, j), (i - 1, j)]
    strands = []
    for s in Q:
        if s in ss:
            e = frozenset((s, ss[s]))
            if e not in strands: strands.append(e)
    sides = [(Q[k], Q[(k + 1) % 4]) for k in range(4)]
    found = set()
    from itertools import product
    for choice in product((0, 1), repeat=len(strands)):
        q = q0
        for e, ch in zip(strands, choice):
            if ch:
                s, t = tuple(e); q = model.slide(q, s, t)
        for F in ([], [0], [1], [2], [3], [0, 2], [1, 3]):
            r = q; ok = True
            for k in F:
                s, t = sides[k]
                ts, tt = model.site_type(r, *s), model.site_type(r, *t)
                if ts == tt and ts in 'UW': r = model.fuse(r, s, t)
                else: ok = False; break
            if not ok: continue
            for cy in model.colcyc[(i, j)]:
                for sh in (0, 1):
                    u = apply(r, cy, sh)
                    if u is None: continue
                    h2 = box.height(u)
                    if h2[c] != h[c]:
                        found.add(1 if h2[c] > h[c] else -1)
            if len(found) == 2: return found
    return found

def main():
    L, M, samples, seed = map(int, sys.argv[1:5])
    random.seed(seed)
    model = Model(L, M)
    box = model.box
    allcyc = model.allcyc
    p = straight(box)
    W = L + 1
    stats = Counter()
    fails = []
    for s in range(samples):
        for _ in range(200 * box.N):
            c = random.choice(allcyc); sh = random.randint(0, 1)
            u = apply(p, c, sh)
            if u is not None: p = list(u)
        q0 = model.clean(p)
        ss = model.single_strands(q0)
        h = box.height(q0)
        m = mvals(model, q0)
        cache = {}
        def can(corner, sign):
            i, j = corner % W, corner // W
            if i == 0 or j == 0 or i == L or j == M: return True
            if corner not in cache: cache[corner] = pushes_at(model, q0, ss, h, i, j)
            return sign in cache[corner]
        steep = []
        for e, v in m.items():
            if v in (-1, 2):
                c1, c2 = dual(e, W)
                hi, lo = (c1, c2) if h[c1] > h[c2] else (c2, c1)
                steep.append((e, v, hi, lo, can(hi, -1) and can(lo, 1)))
        stats['samples'] += 1
        if not steep:
            stats['no steep edge'] += 1; continue
        wit = [t for t in steep if t[4]]
        stats['steep edges'] += len(steep)
        stats['witness edges'] += len(wit)
        if wit: stats['LL holds'] += 1
        if any(t[1] == -1 for t in wit): stats['m=-1 witness'] += 1
        mh = max(h[t[2]] for t in steep)
        if any(t[4] for t in steep if h[t[2]] == mh): stats['max-hi witness'] += 1
        ml = min(h[t[3]] for t in steep)
        if any(t[4] for t in steep if h[t[3]] == ml): stats['min-lo witness'] += 1
        if not wit:
            cut = class_has_cut(model, q0, m, ss)
            stats['LL fails, class has cut' if cut else 'LL FAILS, CUT-FREE'] += 1
            if not cut: fails.append(tuple(q0))
        print(s, dict(stats), flush=True) if s % 10 == 9 else None
    print(dict(stats))
    for t in fails[:3]:
        print("FAIL")
        for z in range(3):
            print("floor", z)
            for y in range(M - 1, -1, -1):
                row = ''
                for x in range(L):
                    a = x + L * (y + M * z); b = t[a]; (bx, by, bz) = box.co[b]
                    row += '^' if bz > z else 'v' if bz < z else '>' if bx > x else '<' if bx < x else 'n' if by > y else 's'
                print("  " + row)

if __name__ == "__main__":
    main()
