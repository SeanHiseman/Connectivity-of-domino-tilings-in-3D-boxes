# Straight-target window lemma. Run with python straight_window.py.
from itertools import combinations, product
from pathlib import Path
import gzip

def moves(sites, side, U, V, actual, available):
    # Sites run counterclockwise from the southwest. V means W after optional slides.
    # Yield (push sign at even i+j, sufficient conditions).
    for k in range(4):
        s = (-1)**k
        e, f = side[k], side[(k+2)%4]
        yield -s, [actual[e][1], available[f][1]]
        for z, kind in ((0, V), (2, U)):
            if k < 2:
                yield s, [available[e][z], available[f][z]]
                yield -s, [kind[a] for a in sites]
            for r, t in ((1, 3), (-1, 2)):
                yield s, [actual[e][z], actual[side[(k+r)%4]][1], kind[sites[(k+t)%4]]]

def formula(x, y):
    n = 14
    clauses = []
    total = 0
    def var():
        nonlocal total
        total += 1
        return total
    def add(*literals):
        clauses.append(literals)
    def edge(a, b):
        return tuple(sorted((a, b)))

    sites = list(product(range(n), repeat=2))
    adj = {a: [] for a in sites}
    actual = {}
    for i, j in sites:
        a = i, j
        for b in [(i+1, j), (i, j+1)]:
            if b in adj:
                adj[a].append(b)
                adj[b].append(a)
                actual[a,b] = [var() for z in range(3)]

    U = {a: var() for a in sites}
    W = {a: var() for a in sites}
    V = {a: var() for a in sites}
    for a in sites:
        add(-W[a], V[a])
        for z, vertical in enumerate(([W[a]], [U[a], W[a]], [U[a]])):
            choices = vertical + [actual[edge(a,b)][z] for b in adj[a]]
            if len(adj[a]) == 4: add(*choices)  # rim cells can be matched outward
            for u, v in combinations(choices, 2): add(-u, -v)

    available = {}
    for e, (h, k, t) in actual.items():
        a, b = e
        add(-h, -k)
        add(-k, -t)
        add(-t, -W[a], -W[b])  # single-edge strands on floor zero
        for c in e: add(-h, -U[a], -U[b], V[c])
        A = available[e] = [var() for z in range(3)]
        for z, u in enumerate((h, k, t)): add(-u, A[z])
        for z, kind in ((0, V), (2, U)):
            for r in (1, z): add(-kind[a], -kind[b], A[r])

    corners = list(product(range(1, n), repeat=2))
    top = x, y
    limit = 29
    levels = range(1-limit, limit+1)
    # B[a][k] means psi(a) >= k.
    B = {a: {k: var() for k in levels} for a in corners}
    add(B[top][1])
    for a in corners:
        i, j = a
        for k in range(2-limit, limit+1):
            add(-B[a][k], B[a][k-1])
        for k in range(1, limit+1):
            # If psi(a) <= -k then psi(top) >= k.
            add(B[a][1-k], B[top][k])
            if a == top: continue
            r = k + int((j,i) < (y,x))
            if r > limit: add(-B[a][k])
            else: add(-B[a][k], B[top][r])

        Q = [(i-1,j-1), (i,j-1), (i,j), (i-1,j)]
        sides = [edge(Q[k], Q[(k+1)%4]) for k in range(4)]
        s = (-1)**(i+j)
        for d, cond in moves(Q, sides, U, V, actual, available):
            add(*[-v for v in cond], B[a][0] if d*s > 0 else -B[a][1])

        # East and north steps. Enforce the difference by two inequalities.
        for b, e, g, sg in [((i+1,j), sides[1], 0, s), ((i,j+1), sides[2], i%2, -s)]:
            if b not in B: continue
            h, l, t = actual[e]
            for cond, m in [([l], -1), ([-h,-t,-l], 0), ([h,-t], 1), ([t,-h], 1), ([h,t], 2)]:
                delta = sg*(g-m)
                for p, q, d in ((a,b,delta), (b,a,-delta)):
                    # psi(p) >= k implies psi(q) >= k+d, including the endpoints.
                    for k in range(-limit, limit+1):
                        if k+d <= -limit: continue
                        clause = [-v for v in cond]
                        if k > -limit: clause.append(-B[p][k])
                        if k+d <= limit: clause.append(B[q][k+d])
                        add(*clause)
    return total, clauses

def check(x, y):
    total, clauses = formula(x, y)
    db = [None] + [frozenset(c) for c in clauses]
    path = Path(__file__).with_name('straight%d%d.txt.gz' % (x, y))
    with gzip.open(path, 'rt') as f:
        for line in f:
            row = list(map(int, line.split()))
            i = row.index(0)
            clause = frozenset(row[:i])
            false = set(clause)  # assume the negation of the new clause
            for hint in row[i+1:]:
                if not 0 < hint < len(db): raise ValueError('Invalid clause number')
                rest = db[hint] - false
                if not rest: break
                if len(rest) != 1: raise ValueError('Expected a unit clause')
                false.add(-next(iter(rest)))
            else:
                raise ValueError('No contradiction')
            db.append(clause)
    if db[-1]: raise ValueError('Missing empty clause')
    print(x, y, 'variables', total, 'clauses', len(clauses), 'derived', len(db)-1-len(clauses))

if __name__ == '__main__':
    for x, y in product((6, 7), repeat=2):
        check(x, y)
