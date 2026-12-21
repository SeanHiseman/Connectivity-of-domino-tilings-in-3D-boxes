"""Second, separately written check of the window certificates win_out/AxB.rup.gz.

Every initial clause is justified by its meaning: cover and overlap clauses
(with hole bits on floors 0 and 3), reachability clauses by the alternating
cancellation lemma, counter clauses by the intended meaning of each counter
bit under one of two sound lower bounds, the two excess units by the colour
count, and every support clause by a fresh breadth-first search over flips
and trits inside the support's own cells that lowers (D, -O, R), where R is
the sum of y over jewels. The hinted proof is then checked with an
assignment array. Standard library only.

Usage: python -B win_check3.py 2x3 2x4 2x5 3x3 4x4 4x5 4x6
"""
import gzip, json, sys, time
from collections import Counter
from itertools import product

def check(path):
    t0 = time.time()
    f = gzip.open(path, 'rt')
    A, B, groups, clauses = json.loads(next(f))
    N = 4
    inside = lambda p: 0 <= p[0] < A and 0 <= p[1] < B and 0 <= p[2] < N
    pos = [(x, y, z) for z in range(N) for y in range(B) for x in range(A)]
    var, dom = {}, [None]
    for p in pos:
        for i in range(3):
            q = list(p); q[i] += 1; q = tuple(q)
            if inside(q):
                var[(p, q)] = len(dom); dom.append((p, q))
    NX = len(dom) - 1
    R = {(x, y): NX + 1 + x * B + y for x in range(A) for y in range(B)}
    hole = {}
    for p in pos:
        if p[2] in (0, 3):
            hole[p] = NX + A * B + 1 + len(hole)
    holecell = {v: p for p, v in hole.items()}
    NBASE = NX + A * B + len(hole)
    def V(p, q):
        return var[(p, q)] if (p, q) in var else var[(q, p)]
    def kind(p, q):
        if p[2] == q[2]: return 'H'
        return 'C' if min(p[2], q[2]) % 2 == 1 else 'J'
    # options per cell
    opts = {p: set() for p in pos}
    for k in range(1, NX + 1):
        for c in dom[k]:
            opts[c].add(k)
    for p, v in hole.items():
        opts[p].add(v)
    cellsof = {k: set(dom[k]) for k in range(1, NX + 1)}
    for v, p in holecell.items():
        cellsof[v] = {p}
    # reach clauses
    valid_r = set()
    z = 1
    for (x, y), r in R.items():
        c = V((x, y, 1), (x, y, 2))
        valid_r.add(frozenset((-c, r)) if (x + y) % 2 == 0 else frozenset((-c, -r)))
    for (x, y), rb in R.items():
        if (x + y) % 2: continue
        for (i, j) in ((x+1, y), (x-1, y), (x, y+1), (x, y-1)):
            if (i, j) not in R: continue
            rw = R[i, j]
            valid_r.add(frozenset((-rb, rw)))
            lo = [(V((x, y, 1), (i, j, 1)),), (V((x, y, 0), (x, y, 1)), V((i, j, 0), (i, j, 1)))]
            up = [(V((x, y, 2), (i, j, 2)),), (V((x, y, 2), (x, y, 3)), V((i, j, 2), (i, j, 3)))]
            for l in lo:
                for u in up:
                    valid_r.add(frozenset([-rw, rb] + [-k for k in l + u]))
    # counter labels
    label = {}
    for S, bits in groups:
        assert len(bits) == len(S) and len(S) >= 2
        for i, v in enumerate(bits, 1):
            assert v > NBASE and v not in label
            label[v] = (Counter(S), i)
    for v, (S, i) in label.items():
        assert all(1 <= abs(l) <= NBASE for l in S)
    full = {}
    for col in (0, 1):
        L = []
        for (x, y) in R:
            if (x + y) % 2 == col:
                L += [-V((x, y, 1), (x, y, 2))] * 2 + [hole[(x, y, 0)], hole[(x, y, 3)]]
        full[col] = (Counter(L), len(L) // 2)   # forbid count >= 2s
    NV = NBASE + len(label)
    # BFS
    cache = {}
    def improves(S):
        doms = [dom[k] for k in S]
        cells = [c for d in doms for c in d]
        mx = min(c[0] for c in cells); my = min(c[1] for c in cells)
        # translation in x is free; translation in y shifts R uniformly only when O is fixed,
        # so key on the actual y offset as well to stay exact.
        key = (frozenset(tuple(sorted(((a-mx, b, h) for a, b, h in d))) for d in doms))
        if key in cache: return cache[key]
        cs = set(cells)
        cyc_list = []
        for (x, y, h) in cs:
            for e1, e2 in (((1,0,0),(0,1,0)), ((1,0,0),(0,0,1)), ((0,1,0),(0,0,1))):
                P = [(x, y, h), (x+e1[0], y+e1[1], h+e1[2]), (x+e1[0]+e2[0], y+e1[1]+e2[1], h+e1[2]+e2[2]), (x+e2[0], y+e2[1], h+e2[2])]
                if all(p in cs for p in P): cyc_list.append(P)
        seenh = set()
        for (x, y, h) in set((x-a, y-b, h-c) for (x, y, h) in cs for a in (0,1) for b in (0,1) for c in (0,1)):
            cube = [(x+a, y+b, h+c) for a in (0,1) for b in (0,1) for c in (0,1)]
            for c0 in cube:
                c1 = (2*x+1-c0[0], 2*y+1-c0[1], 2*h+1-c0[2])
                rest = [q for q in cube if q not in (c0, c1)]
                if not all(q in cs for q in rest) or frozenset(rest) in seenh: continue
                cyc = [rest[0]]
                while len(cyc) < 6:
                    cyc.append(next(q for q in rest if q not in cyc and sum(abs(a-b) for a, b in zip(cyc[-1], q)) == 1))
                assert sum(abs(a-b) for a, b in zip(cyc[-1], cyc[0])) == 1
                seenh.add(frozenset(rest)); cyc_list.append(cyc)
        def score(st):
            E = O = Rs = 0
            for d in st:
                p, q = tuple(d); t = kind(p, q)
                if t == 'C': E += 1
                elif t == 'J': O += 1; Rs += p[1]
            return (E, -O, Rs)
        start = frozenset(frozenset(d) for d in doms)
        s0 = score(start); seen = {start}; fr = [start]; found = None; depth = 0
        while fr and found is None and len(seen) < 400000:
            nxt = []
            for st in fr:
                for cyc in cyc_list:
                    m = len(cyc)
                    e0 = [frozenset((cyc[i], cyc[(i+1) % m])) for i in range(0, m, 2)]
                    e1 = [frozenset((cyc[i], cyc[(i+1) % m])) for i in range(1, m, 2)]
                    for old, new in ((e0, e1), (e1, e0)):
                        if all(e in st for e in old):
                            t = (st - frozenset(old)) | frozenset(new)
                            if t not in seen:
                                seen.add(t); nxt.append(t)
                                if score(t) < s0: found = depth + 1
            fr = nxt; depth += 1
        cache[key] = (found, len(seen))
        return cache[key]
    cnt = Counter(); maxd = 0; maxs = 0
    for c in clauses:
        assert len(set(c)) == len(c) and all(-l not in c for l in c)
        assert all(1 <= abs(l) <= NV for l in c)
        fc = frozenset(c)
        if any(abs(l) in label for l in c):
            pos_c = [l for l in c if l > 0 and l in label]
            if not pos_c:
                assert len(c) == 1
                S, r = label[-c[0]]
                assert any(S == fs and r >= rr for fs, rr in full.values()), 'bad unit'
                cnt['unit'] += 1; continue
            assert len(pos_c) == 1
            S, r = label[pos_c[0]]
            fixed = {}                     # var -> truth, from literal premises
            prem = []
            for l in c:
                if l == pos_c[0]: continue
                if -l in label: prem.append(label[-l])
                else:
                    lam = -l                    # premise: literal lam is true
                    assert fixed.get(abs(lam), lam > 0) == (lam > 0)
                    fixed[abs(lam)] = lam > 0
            def tru(lam):
                return fixed[abs(lam)] == (lam > 0)
            # bound 1: premises occurrence-disjoint inside S, plus fixed-true leftovers
            b1 = -1
            tot = Counter()
            for A2, i2 in prem: tot += A2
            if all(S[lam] >= m for lam, m in tot.items()):
                U = S - tot
                b1 = sum(i2 for _, i2 in prem) + sum(m for lam, m in U.items() if abs(lam) in fixed and tru(lam))
            # bound 2: fixed literals first, residual premises variable-disjoint inside S
            b2 = sum(m for lam, m in S.items() if abs(lam) in fixed and tru(lam))
            used = set()
            for A2, i2 in prem:
                fa = sum(m for lam, m in A2.items() if abs(lam) in fixed and tru(lam))
                rest = {lam: m for lam, m in A2.items() if abs(lam) not in fixed}
                vs = {abs(lam) for lam in rest}
                if (vs & used) or not all(S[lam] >= m for lam, m in rest.items()):
                    b2 = -1; break
                used |= vs
                b2 += max(0, i2 - fa)
            assert max(b1, b2) >= r, ('bad counter', c)
            cnt['counter'] += 1; continue
        if any(abs(l) in R.values() for l in c):
            assert fc in valid_r, ('bad reach', c); cnt['reach'] += 1; continue
        if all(l > 0 for l in c):
            assert any(opts[p] <= fc for p in pos), ('bad cover', c); cnt['cover'] += 1; continue
        assert all(l < 0 for l in c), c
        S = [-l for l in c]
        if len(S) == 2 and cellsof[S[0]] & cellsof[S[1]]:
            cnt['overlap'] += 1; continue
        assert all(k <= NX for k in S), ('hole in support', c)
        cs = [x for k in S for x in dom[k]]
        assert len(set(cs)) == len(cs), ('overlapping support', c)
        found, ns = improves(S)
        assert found is not None, ('no improvement', S)
        maxd = max(maxd, found); maxs = max(maxs, ns); cnt['support'] += 1
    print(path, dict(cnt), 'support classes', len(cache), 'max depth', maxd, 'max states', maxs, '%.0fs' % (time.time() - t0), flush=True)
    db = [None] + [tuple(c) for c in clauses]
    val = [0] * (NV + 1); der = 0
    for line in f:
        row = list(map(int, line.split())); i = row.index(0)
        goal, hints = row[:i], row[i+1:]
        assert all(1 <= abs(l) <= NV for l in goal)
        trail = []
        def mf(l):
            v, s = abs(l), (-1 if l > 0 else 1)
            if val[v] == 0:
                val[v] = s; trail.append(v); return True
            return val[v] == s
        conflict = not all([mf(l) for l in goal])
        if not conflict:
            for k in hints:
                assert 0 < k < len(db)
                free = []; sat = False
                for l in db[k]:
                    v = val[abs(l)]
                    if v == 0: free.append(l)
                    elif (v > 0) == (l > 0): sat = True; break
                if sat: continue
                if not free: conflict = True; break
                assert len(free) == 1, 'hint not unit'
                mf(-free[0])
        assert conflict, 'no conflict'
        for v in trail: val[v] = 0
        db.append(tuple(goal)); der += 1
    assert db[-1] == ()
    print(path, 'derived', der, 'empty clause reached; total %.0fs' % (time.time() - t0), flush=True)

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    from pathlib import Path
    for name in sys.argv[1:]:
        check(str(Path(__file__).resolve().with_name('win_out') / (name + '.rup.gz')))
