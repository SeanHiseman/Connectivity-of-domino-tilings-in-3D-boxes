# Window model: sites x,y in 0..S-1 (S = 2r+2), 3 floors, centre corner p = (S/2, S/2), Q = the 2x2 block.
# Cells outside the available set are frozen (matched outside the window).
# A state is a perfect matching of the available cells.  The m-value of a site-edge is
# [floor0] - [floor1] + [floor2].  A push at p changes m by -1 on the hot pair and +1 on the cold pair.
# This script enumerates all rigid configurations of the column over Q (strict extremum, no push using
# only the column), attaches the outward partners, freezes every other cell, and searches for a detour
# inside the remaining available cells.  Then it tries adding back ring cells.
import itertools, sys
from collections import deque

S = int(sys.argv[1]) if len(sys.argv) > 1 else 4
c0 = S // 2
def cid(x, y, z): return x + S * (y + S * z)
NC = S * S * 3
def xyz(i): return (i % S, (i // S) % S, i // (S * S))
def nbrs(i):
    x, y, z = xyz(i); out = []
    for dx, dy, dz in ((1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)):
        a, b, c = x + dx, y + dy, z + dz
        if 0 <= a < S and 0 <= b < S and 0 <= c < 3: out.append(cid(a, b, c))
    return out
NB = [nbrs(i) for i in range(NC)]
Qsites = [(c0 - 1, c0 - 1), (c0, c0 - 1), (c0, c0), (c0 - 1, c0)]  # a, b, c, d (SW, SE, NE, NW)
a, b, c, d = Qsites
# hot pair: x-direction sides ab and dc ; cold: ad, bc
def sedge(s, t): return (min(s, t), max(s, t))
HOT = [sedge(a, b), sedge(d, c)]
COLD = [sedge(a, d), sedge(b, c)]

def mvals(match):
    m = {}
    for i, j in match.items():
        if j > i:
            (x, y, z), (u, v, w) = xyz(i), xyz(j)
            if z == w:
                e = sedge((x, y), (u, v))
                m[e] = m.get(e, 0) + (-1 if z == 1 else 1)
    return m

ALLCYC = None
def cycles_in(avail):
    av = set(avail); out = []
    def rec(s, path):
        last = path[-1]
        for w in NB[last]:
            if w not in av: continue
            if w == s and len(path) in (4, 6) and path[1] < path[-1]: out.append(tuple(path))
            if w > s and len(path) < 6 and w not in path:
                path.append(w); rec(s, path); path.pop()
    for s in sorted(av): rec(s, [s])
    return out

def apply(t, cyc, sh):
    k = len(cyc)
    for i in range(k // 2):
        if t.get(cyc[(sh + 2 * i) % k]) != cyc[(sh + 2 * i + 1) % k]: return None
    u = dict(t)
    for i in range(k // 2):
        x = cyc[(sh + 2 * i + 1) % k]; y = cyc[(sh + 2 * i + 2) % k]
        u[x] = y; u[y] = x
    return u

def key(t): return tuple(sorted((i, j) for i, j in t.items() if i < j))

def detour(match, avail, cap=500000):
    m0 = mvals(match)
    target = dict(m0)
    for e in HOT: target[e] = target.get(e, 0) - 1
    for e in COLD: target[e] = target.get(e, 0) + 1
    target = {e: v for e, v in target.items() if v != 0}
    cyc = cycles_in(avail)
    seen = {key(match)}; dq = deque([match])
    while dq:
        t = dq.popleft()
        for cy in cyc:
            for sh in (0, 1):
                u = apply(t, cy, sh)
                if u is None: continue
                kk = key(u)
                if kk in seen: continue
                mm = {e: v for e, v in mvals(u).items() if v != 0}
                if mm == target: return True, len(seen)
                seen.add(kk); dq.append(u)
        if len(seen) > cap: return None, len(seen)
    return False, len(seen)

# enumerate matchings of the 12 column cells over Q where each cell is matched within the column
# or to an outward horizontal neighbour (which then must be a ring cell, used once)
col = [cid(x, y, z) for (x, y) in Qsites for z in range(3)]
colset = set(col)
def col_matchings():
    res = []
    def rec(i, match, used):
        while i < len(col) and col[i] in match: i += 1
        if i == len(col):
            res.append(dict(match)); return
        u = col[i]
        for v in NB[u]:
            if v in match or v in used: continue
            if v not in colset:
                # outward: must be horizontal neighbour outside Q
                match[u] = v; match[v] = u
                rec(i + 1, match, used | {v})
                del match[u]; del match[v]
            else:
                match[u] = v; match[v] = u
                rec(i + 1, match, used)
                del match[u]; del match[v]
    rec(0, {}, frozenset())
    return res

def column_push_possible(match):
    # push using only moves inside the column (avail = column cells + their outward partners, but cycles only in column)
    m = mvals(match)
    return None

def main():
    mats = col_matchings()
    print("column configurations", len(mats))
    stats = {}
    fails = []
    for mt in mats:
        m = mvals(mt)
        if not (all(m.get(e, 0) >= 1 for e in HOT) and all(m.get(e, 0) <= 0 for e in COLD)):
            continue
        # skip non-cleaned: doubled edges inside column are allowed; keep all
        avail_col = [i for i in mt]
        ok_col, _ = detour(mt, col)  # moves within column only (outward partners frozen)
        if ok_col:
            stats['column'] = stats.get('column', 0) + 1
            continue
        ok_min, n = detour(mt, avail_col)
        if ok_min:
            stats['with_attached_ring_cells'] = stats.get('with_attached_ring_cells', 0) + 1
            continue
        stats['rigid_when_rest_frozen'] = stats.get('rigid_when_rest_frozen', 0) + 1
        fails.append(mt)
    print(stats)
    # show a few failures
    for mt in fails[:5]:
        print("FROZEN-RIGID:")
        for z in range(3):
            row = []
            for (x, y) in [(c0 - 1, c0), (c0, c0), (c0 - 1, c0 - 1), (c0, c0 - 1)]:
                i = cid(x, y, z); j = mt[i]; (u, v, w) = xyz(j)
                row.append('^' if w > z else 'v' if w < z else '>' if u > x else '<' if u < x else 'n' if v > y else 's')
            print("  floor", z, row[0] + row[1], "/", row[2] + row[3])
    return fails

if __name__ == "__main__":
    main()
