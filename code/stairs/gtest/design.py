"""Search for a counterexample to the weaker hypothesis G (PATHS.md).

Strip family of STRIPS/ROWS (free layer t, a+b = w, n = t-w, h = n+1):
  X = cells of level t with 2 <= k <= h and (i < a or j < b)        (two strips)
  E = row k=0 minus the corner (t,0,0), row k=1 minus d1, d2, t-1      (bottom rows)
  T = triangle i >= a, j >= b, 2 <= k <= n of level t                  (enclosed)
Every cell of T is either LOOSE (in C, paired down) or MISSING (paired up).
The other cells of level t (top triangle k > h, the four omissions) are missing.

Side-safe partners of a missing cell r (see SIDE.md):
  (i)  y = r+e_m whose other lower neighbours avoid X and E, or
  (ii) r in rows k <= 1 (all lower neighbours of r lie in P).
One perfect matching of the whole box, with level-t cells of X,E paired down,
missing cells paired up only through side-safe partners, and T free to do either,
gives C (= X, E and the loose cells) and an exterior W at once.
"""
import sys
import json
import time
from itertools import product


def nbrs(x):
    i, j, k = x
    return ((i-1, j, k), (i+1, j, k), (i, j-1, k), (i, j+1, k), (i, j, k-1), (i, j, k+1))


def lvl(x):
    return x[0]+x[1]+x[2]


def plus(x, m):
    return tuple(v+(d == m) for d, v in enumerate(x))


def minus(x, m):
    return tuple(v-(d == m) for d, v in enumerate(x))


def family(t, a, b, d1, d2):
    w = a+b
    n = t-w
    h = n+1
    L = {(i, j, t-i-j) for i in range(t+1) for j in range(t+1-i)}
    X = {x for x in L if 2 <= x[2] <= h and (x[0] < a or x[1] < b)}
    E = {x for x in L if x[2] == 0 and x != (t, 0, 0)}
    E |= {x for x in L if x[2] == 1 and x[0] not in (d1, d2, t-1)}
    T = {x for x in L if x[0] >= a and x[1] >= b and 2 <= x[2] <= n}
    assert not (X & E) and not (X & T) and not (E & T)
    return L, X, E, T


def safe_up(r, X, E, box, t):
    """Side-safe partners of a missing level-t cell r."""
    out = []
    for m in range(3):
        y = plus(r, m)
        if y not in box:
            continue
        if r[2] <= 1:
            out.append(y)          # rule (ii)
            continue
        others = [minus(y, e) for e in range(3) if e != m]
        if not any(o in X or o in E for o in others):
            out.append(y)          # rule (i)
    return out


def matcher(cells, adj, warm=None):
    mate = {}
    if warm:
        for x, y in warm.items():
            if x in cells and y in cells and y in adj[x]:
                mate[x] = y
    even = sorted(x for x in cells if lvl(x) % 2 == 0)
    if 2*len(even) != len(cells):
        return None
    for root in even:
        if root in mate:
            continue
        hit = next((v for v in adj[root] if v not in mate), None)
        if hit is not None:
            mate[root], mate[hit] = hit, root
            continue
        parent = {}
        queue = [root]
        found = None
        for u in queue:
            for v in adj[u]:
                if v in parent:
                    continue
                parent[v] = u
                if v not in mate:
                    found = v
                    break
                queue.append(mate[v])
            if found is not None:
                break
        if found is None:
            return None
        v = found
        while True:
            u = parent[v]
            old = mate.get(u)
            mate[v], mate[u] = u, v
            if u == root:
                break
            v = old
    return mate


def build(t, a, b, d1, d2, dims):
    box = set(product(*map(range, dims)))
    L, X, E, T = family(t, a, b, d1, d2)
    assert L <= box
    missing_only = L - X - E - T
    allowed_up = {}
    for r in missing_only | T:
        allowed_up[r] = set(safe_up(r, X, E, box, t))
    adj = {x: [] for x in box}
    def ok(u, v):
        lu, lv = lvl(u), lvl(v)
        if lu > lv:
            u, v, lu, lv = v, u, lv, lu
        # u lower, v higher (levels differ by one)
        if lv < t:
            return True
        if lu > t:
            return True
        if lv == t:       # u at t-1, v at t: v must be in C (X, E or loose T)
            return v in X or v in E or v in T
        # lu == t, lv == t+1: u must be missing, partner side-safe
        return u in allowed_up and v in allowed_up[u]
    for x in box:
        for y in nbrs(x):
            if y in box and ok(x, y):
                adj[x].append(y)
    return box, L, X, E, T, missing_only, adj


def main():
    t, a, b, d1, d2 = map(int, sys.argv[1:6])
    dims = tuple(map(int, sys.argv[6].split('x'))) if len(sys.argv) > 6 else (t+2, t+2, t+2+(t % 2))
    t0 = time.time()
    box, L, X, E, T, miss, adj = build(t, a, b, d1, d2, dims)
    n = t-a-b
    q_formula = (t+1)**2//4 - (a+b)*n - 2*t + 3
    print(f't={t} a={a} b={b} n={n} d=({d1},{d2},{t-1}) box={dims}  |X|={len(X)} |E|={len(E)} |T|={len(T)} q(formula)={q_formula}', flush=True)
    unsafe_T = [r for r in T if not any(lvl(v) == t+1 for v in adj[r])]
    print('cells of T with no side-safe partner (forced loose):', len(unsafe_T), sorted(unsafe_T), flush=True)
    mate = matcher(box, adj)
    if mate is None:
        print('NO perfect matching with these rules', f'({time.time()-t0:.0f}s)')
        return
    loose = sorted(r for r in T if lvl(mate[r]) == t-1)
    C = X | E | set(loose)
    print(f'FOUND: loose cells {len(loose)} (formula q={q_formula}) ({time.time()-t0:.0f}s)', flush=True)
    print('loose:', loose)
    out = {'t': t, 'a': a, 'b': b, 'd': [d1, d2, t-1], 'dims': list(dims),
           'C': sorted(C), 'tiling': sorted([list(x), list(y)] for x, y in mate.items() if x < y)}
    name = f'design_t{t}_a{a}_b{b}_d{d1}-{d2}.json'
    json.dump(out, open(name, 'w'))
    print('saved', name)


if __name__ == '__main__':
    main()
