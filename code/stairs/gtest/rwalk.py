"""Random walks of actual flips and trits; the landing half must never change.

Standalone sanity check of Lemma 3 in SIDE.md for a certificate, independent of
the proof.  For Z = R and Z = R + {r, W(r)} for chosen missing cells r, start
from the left tiling (plus the domino r-W(r)) and apply random moves whose
support lies in Z.  Moves are chosen near the top of the strips, near r, and in
the top three levels.  After every move the landing half is recomputed.
"""
import json
import random
import sys
from itertools import product


def nbrs(x):
    i, j, k = x
    return ((i-1, j, k), (i+1, j, k), (i, j-1, k), (i, j+1, k), (i, j, k-1), (i, j, k+1))


def supports(p, Z):
    out = []
    def extend(path):
        if len(path) in (4, 6) and p in nbrs(path[-1]) and path[1] < path[-1]:
            if len(path) == 4 or all(sum(c)-6*min(c) == 3 for c in zip(*path)):
                out.append(tuple(path))
        if len(path) < 6:
            for y in nbrs(path[-1]):
                if y in Z and y not in path and all(max(c)-min(c) <= 1 for c in zip(*path, y)):
                    extend(path+[y])
    extend([p])
    return out


def main(path, steps, seed, pairs, control=False):
    rng = random.Random(seed)
    d = json.load(open(path))
    t, a, b = d['t'], d['a'], d['b']
    n = t-a-b
    h = n+1
    box = set(product(*map(range, d['dims'])))
    C = {tuple(x) for x in d['C']}
    R = {x for x in box if sum(x) < t} | C
    W = {}
    for u, v in d['W']:
        W[tuple(u)], W[tuple(v)] = tuple(v), tuple(u)
    base = {}
    for u, v in d['left']:
        base[tuple(u)], base[tuple(v)] = tuple(v), tuple(u)
    Xh = [x for x in C if x[2] == h and sum(x) == t]
    YnL = lambda v: v[2] == n and sum(v) == t-1 and v[0] < a

    def half(T):
        down = [x for x in Xh if T[x][2] == n]
        assert len(down) == 1
        return YnL(T[down[0]])

    missing = sorted(x for x in box if sum(x) == t and x not in C)
    X = {x for x in C if sum(x) == t and 2 <= x[2] <= h and (x[0] < a or x[1] < b)}
    unsafe = {}
    for r in missing:
        if r[2] < 2:
            continue
        for m in range(3):
            y = tuple(v+(e == m) for e, v in enumerate(r))
            dn = [tuple(v-(e == l) for e, v in enumerate(y)) for l in range(3) if l != m]
            if y in box and any(z in X for z in dn):
                unsafe[r] = y
                break
    chosen = [None]
    if control:
        chosen = rng.sample(sorted(unsafe), int(pairs))
    elif pairs == 'all':
        chosen += missing
    else:
        chosen += rng.sample(missing, int(pairs))
    top = [x for x in R if sum(x) >= t-2 and x[2] >= n-3 and (x[0] <= a+2 or x[1] <= b+2)]
    report = []
    for r in chosen:
        Z = set(R)
        T = dict(base)
        label = 'R'
        if r is not None:
            y = W[r]
            if control:
                y = unsafe[r]
            Z |= {r, y}
            T[r], T[y] = y, r
            label = f'R+{r}-{y}'
        near = [x for x in Z if sum(x) >= t-3 and (r is None or sum(abs(p-q) for p, q in zip(x, r)) <= 4)]
        upper = [x for x in Z if sum(x) >= t-2]
        cache = {}
        start = half(T)
        moved = top_moves = 0
        for s in range(steps):
            u = rng.random()
            pool = top if u < 0.4 else near if u < 0.7 else upper
            c = rng.choice(pool)
            if c not in cache:
                cache[c] = supports(c, Z)
            sup = cache[c]
            if not sup:
                continue
            cyc = rng.choice(sup)
            m = len(cyc)
            if all(T[cyc[i]] == cyc[(i+1) % m] for i in range(0, m, 2)):
                pairs_new = [(cyc[i], cyc[(i+1) % m]) for i in range(1, m, 2)]
            elif all(T[cyc[i]] == cyc[(i+1) % m] for i in range(1, m, 2)):
                pairs_new = [(cyc[i], cyc[(i+1) % m]) for i in range(0, m, 2)]
            else:
                continue
            for p, q in pairs_new:
                T[p], T[q] = q, p
            moved += 1
            if any(x in Xh for x in cyc):
                top_moves += 1
            if half(T) != start:
                assert control, ('landing half changed', label, s)
                report.append(f'CONTROL {label}: landing half changed after {moved} moves')
                break
        else:
            report.append(f'{"CONTROL " if control else ""}{label}: {moved} moves applied, {top_moves} touching row h, landing half unchanged')
        print(report[-1], flush=True)
    return report


if __name__ == '__main__':
    main(sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4], len(sys.argv) > 5 and sys.argv[5] == 'control')
