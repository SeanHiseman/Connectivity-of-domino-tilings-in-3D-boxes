# Sample random tilings of L x M x 3 by a Markov chain of flips/trits, find strict local extrema of H,
# and determine the smallest window radius r (0,1,2) in which a detour pushes the extremum.
import sys, random
sys.setrecursionlimit(10000)
from detour import Box, apply
from collections import deque, Counter

def straight(box):
    L, M = box.L, box.M
    p = [0] * box.N
    for z in range(3):
        for y in range(M):
            for x in range(L):
                i = x + L * (y + M * z)
                if L % 2 == 0:
                    p[i] = i + 1 if x % 2 == 0 else i - 1
                else:
                    p[i] = i + L if y % 2 == 0 else i - L
    return p

def window_cells(box, ci, cj, r):
    L, M = box.L, box.M
    xs = [x for x in range(L) if abs(x - (ci - 0.5)) <= r + 0.5]
    ys = [y for y in range(M) if abs(y - (cj - 0.5)) <= r + 0.5]
    return [x + L * (y + M * z) for x in xs for y in ys for z in range(3)]

cyc_cache = {}
def wcycles(box, ci, cj, r):
    key = (ci, cj, r)
    if key not in cyc_cache:
        cyc_cache[key] = box.cycles_in(window_cells(box, ci, cj, r))
    return cyc_cache[key]

def local_height_change(box, h, u, ci, cj):
    return box.height(u)

def detour_radius(box, p, ci, cj, sign, rmax, cap):
    W = box.L + 1
    h = box.height(p)
    target = list(h); target[ci + W * cj] += 4 * sign
    for r in range(rmax + 1):
        cyc = wcycles(box, ci, cj, r)
        start = tuple(p); seen = {start}; dq = deque([start])
        while dq:
            t = dq.popleft()
            for c in cyc:
                for sh in (0, 1):
                    u = apply(t, c, sh)
                    if u is None or u in seen:
                        continue
                    if box.height(u) == target:
                        return r, len(seen)
                    seen.add(u); dq.append(u)
            if len(seen) > cap:
                break
    return None, len(seen)

def has_cut(box, p):
    L, M = box.L, box.M
    co = box.co
    for c in range(1, L):
        if all(not (co[i][0] == c - 1 and p[i] == i + 1) for i in range(box.N)): return True
    for c in range(1, M):
        if all(not (co[i][1] == c - 1 and p[i] == i + L) for i in range(box.N)): return True
    for c in (1, 2):
        if all(not (co[i][2] == c - 1 and p[i] == i + L * M) for i in range(box.N)): return True
    return False

def main():
    L, M, samples, seed = map(int, sys.argv[1:5])
    rmax = int(sys.argv[5]) if len(sys.argv) > 5 else 2
    random.seed(seed)
    box = Box(L, M)
    allcyc = box.cycles_in(range(box.N))
    p = straight(box)
    W = L + 1
    inner = [(i, j) for i in range(1, L) for j in range(1, M)]
    stats = Counter()
    hard = []
    for s in range(samples):
        for _ in range(20 * box.N):
            c = random.choice(allcyc); sh = random.randint(0, 1)
            u = apply(p, c, sh)
            if u is not None:
                p = list(u)
        h = box.height(p)
        cut = has_cut(box, p)
        stats['samples'] += 1
        stats['samples_with_cut'] += cut
        for (i, j) in inner:
            v = h[i + W * j]
            nbv = [h[i - 1 + W * j], h[i + 1 + W * j], h[i + W * (j - 1)], h[i + W * (j + 1)]]
            if all(x < v for x in nbv): sign = -1
            elif all(x > v for x in nbv): sign = 1
            else: continue
            r, ex = detour_radius(box, p, i, j, sign, rmax, 300000)
            stats[('r', r)] += 1
            if r is None or r >= 1:
                hard.append((tuple(p), i, j, sign, r))
    print(dict(stats))
    for (t, i, j, sign, r) in hard[:6]:
        print("example corner", (i, j), "sign", sign, "radius", r)
        for z in range(3):
            print("floor", z)
            for y in range(M - 1, -1, -1):
                s = ''
                for x in range(L):
                    a = x + L * (y + M * z); b = t[a]; (bx, by, bz) = box.co[b]
                    s += '^' if bz > z else 'v' if bz < z else '>' if bx > x else '<' if bx < x else 'n' if by > y else 's'
                print("  " + s)

if __name__ == "__main__":
    main()
