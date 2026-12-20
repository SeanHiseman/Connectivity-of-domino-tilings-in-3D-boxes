"""Third, independent check of the 6x6x4 certificate pat_664.txt.gz.

The clause list built by pat_verify.formula is used only as data. Every
initial clause is justified here from its meaning:
  * cell cover, overlap and positivity clauses by definition;
  * reachability clauses by the alternating cancellation lemma;
  * every support clause by a breadth-first search over flips and trits
    inside the support's own cells, which must reach a strictly smaller
    (E, -O). No stored move sequence is used.
The hinted proof is then checked with an assignment array.
Standard library only.

Usage: python -B pat_check3.py [folder containing pat_664.txt.gz]
"""
import gzip
import json
import sys
import time
from pathlib import Path

HERE = sys.argv[1] if len(sys.argv) > 1 else str(Path(__file__).resolve().parent)
sys.path.insert(0, HERE)
from pat_verify import formula  # data only

A, B, N = 6, 6, 4


def inside(p):
    return 0 <= p[0] < A and 0 <= p[1] < B and 0 <= p[2] < N


# Variable numbering: cells with x fastest, then y, then z; for each cell the
# edges in directions x, y, z that stay in the box. Reach bits follow.
pos = [(i % A, (i // A) % B, i // (A * B)) for i in range(A * B * N)]
var, dom = {}, [None]
for p in pos:
    for i in range(3):
        q = list(p)
        q[i] += 1
        q = tuple(q)
        if inside(q):
            var[(p, q)] = len(dom)
            dom.append((p, q))
NX = len(dom) - 1
cover = {p: set() for p in pos}
for k in range(1, NX + 1):
    for c in dom[k]:
        cover[c].add(k)


def kind(p, q):
    """'C' crossing (between floors 1 and 2), 'J' jewel, 'H' horizontal."""
    if p[2] == q[2]:
        return 'H'
    return 'C' if min(p[2], q[2]) % 2 == 1 else 'J'


CROSS = {k for k in range(1, NX + 1) if kind(*dom[k]) == 'C'}
R = {(x, y): NX + 1 + x * B + y for x in range(A) for y in range(B)}
NV = NX + A * B


def V(p, q):
    return var[(p, q)] if (p, q) in var else var[(q, p)]


# The valid reachability clauses at the middle gap z = 1.
z = 1
valid_r = set()
for (x, y), r in R.items():
    c = V((x, y, z), (x, y, z + 1))
    if (x + y) % 2 == 0:
        valid_r.add(frozenset((-c, r)))     # a black crossing is a start
    else:
        valid_r.add(frozenset((-c, -r)))    # a white crossing is never reached
for (x, y), rb in R.items():
    if (x + y) % 2:
        continue
    for (i, j) in ((x+1, y), (x-1, y), (x, y+1), (x, y-1)):
        if (i, j) not in R:
            continue
        rw = R[i, j]
        valid_r.add(frozenset((-rb, rw)))   # black -> any white neighbour
        lo = [(V((x, y, z), (i, j, z)),),
              (V((x, y, z-1), (x, y, z)), V((i, j, z-1), (i, j, z)))]
        up = [(V((x, y, z+1), (i, j, z+1)),),
              (V((x, y, z+1), (x, y, z+2)), V((i, j, z+1), (i, j, z+2)))]
        for l in lo:                        # white -> black on an available edge
            for u in up:
                valid_r.add(frozenset([-rw, rb] + [-k for k in l + u]))


def adjacent(p, q):
    return sum(abs(a - b) for a, b in zip(p, q)) == 1


def canon(doms):
    """Translate a support so its minimum x, y are 0 and its minimum floor is 0 or 1."""
    cells = [c for d in doms for c in d]
    mx = min(c[0] for c in cells)
    my = min(c[1] for c in cells)
    mz = min(c[2] for c in cells)
    mz -= mz % 2
    return frozenset(tuple(sorted((a-mx, b-my, h-mz) for a, b, h in d)) for d in doms)


cache = {}


def improves(S):
    """BFS over the retilings of cells(S) by flips and trits inside cells(S).
    Returns (depth of the first strictly better tiling or None, states seen)."""
    doms = [dom[k] for k in S]
    key = canon(doms)
    if key in cache:
        return cache[key]
    cells = set(c for d in doms for c in d)
    cycles = []
    for (x, y, h) in cells:                 # unit squares with all cells in the support
        for e1, e2 in (((1, 0, 0), (0, 1, 0)), ((1, 0, 0), (0, 0, 1)), ((0, 1, 0), (0, 0, 1))):
            P = [(x, y, h), (x+e1[0], y+e1[1], h+e1[2]),
                 (x+e1[0]+e2[0], y+e1[1]+e2[1], h+e1[2]+e2[2]), (x+e2[0], y+e2[1], h+e2[2])]
            if all(p in cells for p in P):
                cycles.append(P)
    anchors = set((x-a, y-b, h-c) for (x, y, h) in cells
                  for a in (0, 1) for b in (0, 1) for c in (0, 1))
    seen_hex = set()
    for (x, y, h) in anchors:               # unit cubes minus an antipodal pair
        cube = [(x+a, y+b, h+c) for a in (0, 1) for b in (0, 1) for c in (0, 1)]
        for c0 in cube:
            c1 = (2*x+1-c0[0], 2*y+1-c0[1], 2*h+1-c0[2])
            rest = [q for q in cube if q not in (c0, c1)]
            if not all(q in cells for q in rest) or frozenset(rest) in seen_hex:
                continue
            cyc = [rest[0]]
            while len(cyc) < 6:
                cyc.append(next(q for q in rest if q not in cyc and adjacent(cyc[-1], q)))
            assert adjacent(cyc[-1], cyc[0])
            seen_hex.add(frozenset(rest))
            cycles.append(cyc)

    def score(state):
        E = O = 0
        for d in state:
            t = kind(*tuple(d))
            E += t == 'C'
            O += t == 'J'
        return (E, -O)

    start = frozenset(frozenset(d) for d in doms)
    s0 = score(start)
    seen = {start}
    frontier = [start]
    found = None
    depth = 0
    while frontier and found is None and len(seen) < 300000:
        nxt = []
        for st in frontier:
            for cyc in cycles:
                m = len(cyc)
                e0 = [frozenset((cyc[i], cyc[(i+1) % m])) for i in range(0, m, 2)]
                e1 = [frozenset((cyc[i], cyc[(i+1) % m])) for i in range(1, m, 2)]
                for old, new in ((e0, e1), (e1, e0)):
                    if all(e in st for e in old):
                        t = (st - frozenset(old)) | frozenset(new)
                        if t not in seen:
                            seen.add(t)
                            nxt.append(t)
                            if score(t) < s0:
                                found = depth + 1
        frontier = nxt
        depth += 1
    cache[key] = (found, len(seen))
    return cache[key]


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    t0 = time.time()
    with gzip.open(str(Path(HERE) / 'pat_664.txt.gz'), 'rt') as f:
        walks = json.loads(next(f))
        clauses = formula(walks)
        assert max(abs(l) for c in clauses for l in c) <= NV
        count = {'cover': 0, 'positivity': 0, 'overlap': 0, 'reach': 0, 'support': 0}
        deepest = most = 0
        for c in clauses:
            c = list(c)
            assert len(set(c)) == len(c) and all(-l not in c for l in c)
            if any(abs(l) > NX for l in c):
                assert frozenset(c) in valid_r, c
                count['reach'] += 1
                continue
            if all(l > 0 for l in c):
                s = set(c)
                if CROSS <= s:
                    count['positivity'] += 1
                    continue
                assert any(cover[p] <= s for p in pos), c
                count['cover'] += 1
                continue
            assert all(l < 0 for l in c), c
            S = [-l for l in c]
            cs = [x for k in S for x in dom[k]]
            if len(set(cs)) < len(cs):        # two overlapping dominoes
                count['overlap'] += 1
                continue
            found, nseen = improves(S)
            assert found is not None, ('no improvement found', S)
            deepest, most = max(deepest, found), max(most, nseen)
            count['support'] += 1
        print(len(clauses), 'initial clauses justified:', count)
        print(len(cache), 'support classes up to translation; every one improves within',
              deepest, 'moves (at most', most, 'states searched)')

        db = [None] + [tuple(c) for c in clauses]
        val = [0] * (NV + 1)
        derived = 0
        for line in f:
            row = list(map(int, line.split()))
            i = row.index(0)
            goal, hints = row[:i], row[i+1:]
            assert all(1 <= abs(l) <= NV for l in goal)
            trail = []

            def make_false(l):
                v, s = abs(l), (-1 if l > 0 else 1)
                if val[v] == 0:
                    val[v] = s
                    trail.append(v)
                    return True
                return val[v] == s

            conflict = not all([make_false(l) for l in goal])   # tautology
            if not conflict:
                for k in hints:
                    assert 0 < k < len(db)
                    free, sat = [], False
                    for l in db[k]:
                        v = val[abs(l)]
                        if v == 0:
                            free.append(l)
                        elif (v > 0) == (l > 0):
                            sat = True
                            break
                    if sat:
                        continue
                    if not free:
                        conflict = True
                        break
                    assert len(free) == 1, 'hint clause is not unit'
                    make_false(-free[0])
            assert conflict, 'hints give no conflict'
            for v in trail:
                val[v] = 0
            db.append(tuple(goal))
            derived += 1
    assert db[-1] == ()
    print(derived, 'derived clauses checked; the last is empty (%.0f s)' % (time.time() - t0))


if __name__ == '__main__':
    main()
