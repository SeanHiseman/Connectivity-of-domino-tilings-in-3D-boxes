"""Sampled stress test of P_N (potential b) and of locality beyond exhaustive sizes (notes/LOOPS.md section 4).

    python -B six_stress.py a b N mode count [seed]

UNCERTIFIED SAT SAMPLING.  The SAT solver only proposes starting tilings; nothing about
completeness or about the distribution is claimed.  Every improvement reported is a
replayed sequence of moves; every "complete component" was enumerated here.

mode 'iso':  tilings with E > 0 and no flip at all (flip components of size one).
mode 'loc':  tilings with E > 0, no flip lowering b, at most 4 flips available in all.
For each sample: enumerate its flip component (cap 100000); if complete, take
m = min b and test
  P_N:       some trit out of the component reaches, after flips, b < m (best first,
             cap 50000 states per trit target, all members tried);
  locality:  for each minimizer (at most 20): the outermost site of the crossing loops
             for 3x + 2y, every pair at that site, the nearest crossing level(s), and a
             search inside the two pairs around it with everything else frozen;
             if that fails: the other 7 directions and every level.
The enclosure count (cycle-arc cross terms / 4) is recorded at each minimizer.
"""
from collections import Counter, defaultdict
from heapq import heappop, heappush
from itertools import combinations
import json
import random
import sys
import time

from pysat.card import CardEnc
from pysat.solvers import Cadical153

import landscape as ls
from six_loops import Shape, analyse
from six_local import outermost, DIRS
from six_loops import nearest_levels, nearest_levels_loop


class BitBox:
    def __init__(self, a, b, N):
        self.a, self.b, self.N = a, b, N
        self.n, self.pos, _, self.squares, self.hexes = ls.setup(a, b, N)
        self.s = a * b
        self.strides = (1, a, a * b)
        n, s = self.n, self.s
        self.Emask = sum(1 << (p + 2 * n) for p in range(n - s) if (p // s + 1) % 2 == 0)
        self.Omask = sum(1 << (p + 2 * n) for p in range(n - s) if (p // s + 1) % 2 == 1)
        self.flips = self.patterns(self.squares)
        self.trits = self.patterns(self.hexes)
        self.win = {}
        for g in range(2, N, 2):
            fl = range(g - 2, g + 2)
            ins = lambda c: all(self.pos[i][2] in fl for i in c)
            self.win[g] = (self.patterns([c for c in self.squares if ins(c)]),
                           self.patterns([c for c in self.hexes if ins(c)]))
        self.sh = Shape(a, b, N)
        self.near_cache = {}

    def edge(self, p, q):
        return min(p, q) + self.n * self.strides.index(abs(p - q))

    def encode(self, t):
        return sum(1 << self.edge(p, q) for p, q in enumerate(t) if p < q)

    def decode(self, x):
        t = bytearray(self.n) if self.n <= 256 else [0] * self.n
        while x:
            bit = x & -x
            axis, p = divmod(bit.bit_length() - 1, self.n)
            q = p + self.strides[axis]
            t[p], t[q] = q, p
            x ^= bit
        return bytes(t) if self.n <= 256 else tuple(t)

    def patterns(self, cycles):
        groups = defaultdict(int)
        for c in cycles:
            edges = [self.edge(p, q) for p, q in zip(c, c[1:] + c[:1])]
            origin = min(c)
            mask = sum(1 << (e - origin) for e in edges)
            for j in (0, 1):
                shifts = tuple(sorted(e - origin for e in edges[j::2]))
                groups[shifts, mask] |= 1 << origin
        return [(shifts, mask, sites) for (shifts, mask), sites in groups.items()]

    @staticmethod
    def moves(x, patterns):
        for shifts, mask, sites in patterns:
            for k in shifts:
                sites &= x >> k
            while sites:
                bit = sites & -sites
                yield x ^ (mask << (bit.bit_length() - 1))
                sites ^= bit

    def pot(self, x):
        return ((x & self.Emask).bit_count(), -(x & self.Omask).bit_count())

    def closure(self, x, pats, cap):
        seen, todo = {x}, [x]
        while todo:
            for u in self.moves(todo.pop(), pats):
                if u not in seen:
                    seen.add(u)
                    todo.append(u)
                    if len(seen) > cap:
                        return None
        return seen

    def search(self, starts, flips, trits, m, cap):
        """Best first over (tiling, trit used); success = trit used and pot < m.
        Returns path [(x, kind)], False if exhausted, None if capped."""
        prev = {(x, 0): None for x in starts}
        heap = [(self.pot(x), 0, i, x) for i, x in enumerate(starts)]
        n = len(heap)
        while heap:
            v, negph, _, u = heappop(heap)
            ph = -negph
            if ph == 1 and v < m:
                path, node = [], (u, 1)
                while node is not None:
                    path.append(node)
                    node = prev[node]
                return path[::-1]
            nxt = [(w, ph) for w in self.moves(u, flips)]
            if ph == 0 and trits is not None:
                nxt += [(w, 1) for w in self.moves(u, trits)]
            for node in nxt:
                if node not in prev:
                    prev[node] = (u, ph)
                    n += 1
                    heappush(heap, (self.pot(node[0]), -node[1], n, node[0]))
            if len(prev) > cap:
                return None
        return False


def search_near(box, x, g, m, v, r, cap=100000):
    """Trit and flips before it within Chebyshev distance r of base site v (window floors of
    level g); flips after the trit anywhere in the window.  True / False / None (capped)."""
    key = (g, v, r)
    if key not in box.near_cache:
        vx, vy = box.sh.xy(v)
        fl = range(g - 2, g + 2)
        ok = lambda c: all(box.pos[i][2] in fl and max(abs(box.pos[i][0] - vx), abs(box.pos[i][1] - vy)) <= r
                           for i in c)
        box.near_cache[key] = (box.patterns([c for c in box.squares if ok(c)]),
                               box.patterns([c for c in box.hexes if ok(c)]))
    f0, t0 = box.near_cache[key]
    f1 = box.win[g][0]
    prev = {(x, 0)}
    heap, n = [(box.pot(x), 0, 0, x)], 0
    while heap:
        val, negph, _, u = heappop(heap)
        if negph == -1 and val < m:
            return True
        nxt = [(w, 0) for w in box.moves(u, f0)] + [(w, 1) for w in box.moves(u, t0)] if negph == 0 \
            else [(w, 1) for w in box.moves(u, f1)]
        for node in nxt:
            if node not in prev:
                prev.add(node)
                n += 1
                heappush(heap, (box.pot(node[0]), -node[1], n, node[0]))
        if len(prev) > cap:
            return None
    return False


def sat_samples(box, mode, count, seed):
    n, s = box.n, box.s
    var, incident = {}, [[] for _ in range(n)]
    for p in range(n):
        for st in box.strides:
            q = p + st
            if q < n and sum(abs(u - v) for u, v in zip(box.pos[p], box.pos[q])) == 1:
                var[p, q] = len(var) + 1
                incident[p].append(var[p, q])
                incident[q].append(var[p, q])
    clauses = []
    for nb in incident:
        clauses.append(nb)
        clauses.extend([-u, -v] for u, v in combinations(nb, 2))
    clauses.append([var[p, p + s] for p in range(n - s) if (p // s + 1) % 2 == 0])   # E > 0
    flags = []
    for c in box.squares:
        ids = [var[min(p, q), max(p, q)] for p, q in zip(c, c[1:] + c[:1])]
        for x, y in (ids[::2], ids[1::2]):
            # the pair x, y is flippable; is the flip b-decreasing?
            zs = [box.pos[i][2] for i in c]
            vertical_pair = None
            if len(set(zs)) == 2:
                ex = [(c[k], c[(k + 1) % 4]) for k in range(4)]
                pair = [ex[0], ex[2]] if x == ids[0] else [ex[1], ex[3]]
                vertical_pair = all(abs(p - q) == s for p, q in pair)
                gap = max(zs)
                lowers = (vertical_pair and gap % 2 == 0) or (not vertical_pair and gap % 2 == 1)
            else:
                lowers = False
            if mode == 'iso' or lowers:
                clauses.append([-x, -y])
            else:
                flags.append(len(var) + len(flags) + 1)
                clauses.append([-x, -y, flags[-1]])
    if mode == 'loc':
        clauses.extend(CardEnc.atmost(flags, bound=4, top_id=len(var) + len(flags)).clauses)
    rnd = random.Random(seed)
    out = []
    with Cadical153(bootstrap_with=clauses) as solver:
        while len(out) < count:
            solver.set_phases([v if rnd.random() < 0.5 else -v for v in range(1, len(var) + 1)])
            if not solver.solve():
                break
            model = set(solver.get_model())
            t = bytearray(n) if n <= 256 else [0] * n
            block = []
            for (p, q), v in var.items():
                if v in model:
                    t[p], t[q] = q, p
                    block.append(-v)
            out.append(bytes(t) if n <= 256 else tuple(t))
            solver.add_clause(block)
    return out


def walk_test(box, xs, seed, steps=200):
    """Is the enclosure count changed by flips?  Random flip/trit walks from samples with enc != 0."""
    rnd = random.Random(seed)
    ch = Counter()
    starts = [x for x in xs if analyse(box.decode(x), box.sh)['X_ca']][:30]
    for x in starts:
        e = analyse(box.decode(x), box.sh)['X_ca']
        for _ in range(steps):
            opts = [(w, 'flip') for w in box.moves(x, box.flips)] + [(w, 'trit') for w in box.moves(x, box.trits)]
            x0 = x
            x, kind = rnd.choice(opts)
            e2 = analyse(box.decode(x), box.sh)['X_ca']
            dE = box.pot(x)[0] != box.pot(x0)[0]
            ch[kind + (' changing E' if dE else ''), 'enc changes' if e2 != e else 'enc same'] += 1
            e = e2
    print(f'  random walks from {len(starts)} samples with enc != 0:', dict(sorted(ch.items())))


def hexs(t):
    return t.hex() if isinstance(t, bytes) else ','.join(map(str, t))


def run(a, b, N, mode, count, seed=1):
    box = BitBox(a, b, N)
    t0 = time.time()
    seeds = sat_samples(box, mode, count, seed)
    print(f'{a}x{b}x{N} mode {mode}: {len(seeds)} uncertified SAT samples in {time.time() - t0:.0f}s',
          flush=True)
    out, encs, notes, trit_enc = Counter(), Counter(), [], Counter()
    seen = set()
    for t in seeds:
        x = box.encode(t)
        assert box.decode(x) == t
        if x in seen:
            out['sample in a component already tested'] += 1
            continue
        X = box.closure(x, box.flips, 100000)
        if X is None:
            out['component over 100000 (skipped)'] += 1
            continue
        seen |= X
        out['complete components'] += 1
        pots = {u: box.pot(u) for u in X}
        m = min(pots.values())
        if m[0] == 0:
            out['component done (E = 0 reachable by flips)'] += 1
            continue
        mins = sorted(u for u in X if pots[u] == m)
        out[f'size {"1" if len(X) == 1 else "2-99" if len(X) < 100 else "100+"}'] += 1
        # P_N: one trit out of X, then flips, to b < m
        path = box.search(sorted(X), box.flips, box.trits, m, 200000)
        if path:
            # replay with landscape.moves (independent of the bit generators)
            ts = [box.decode(u) for u, _ in path]
            assert ts[0] in {box.decode(u) for u in X}
            kinds = [k for _, k in path]
            for (u, k0), (w, k1) in zip(zip(ts, kinds), zip(ts[1:], kinds[1:])):
                trit = k1 > k0
                assert any(v == w for _, v in ls.moves(u, [] if trit else box.squares,
                                                         box.hexes if trit else []))
            assert sum(k1 > k0 for k0, k1 in zip(kinds, kinds[1:])) == 1
            assert box.pot(path[-1][0]) < m
            out['P_N: improving trit found (replayed)'] += 1
            k = next(i for i, (k0, k1) in enumerate(zip(kinds, kinds[1:])) if k1 > k0)
            e0 = analyse(ts[k], box.sh)['X_ca'] / 4
            e1 = analyse(ts[k + 1], box.sh)['X_ca'] / 4
            trit_enc[('E drops' if box.pot(path[-1][0])[0] < m[0] else 'E same',
                      'enc 0 -> 0' if e0 == e1 == 0 else
                      '|enc| down' if abs(e1) < abs(e0) else '|enc| up' if abs(e1) > abs(e0)
                      else 'enc same' if e0 == e1 else 'enc changes sign')] += 1
        elif path is False:
            out['P_N FAILS (exhausted)'] += 1
            notes.append({'kind': 'P_N exhausted', 'T': hexs(box.decode(mins[0])),
                          'm': m, 'size': len(X)})
        else:
            out['P_N unresolved (capped)'] += 1
            notes.append({'kind': 'P_N capped', 'T': hexs(box.decode(mins[0])), 'm': m, 'size': len(X)})
        # locality at each minimizer
        for u in mins[:20]:
            T = box.decode(u)
            A = analyse(T, box.sh)
            encs[A['X_ca'] / 4] += 1
            v, cands = outermost(A, box.sh, DIRS[0])
            lv = sorted(set().union(*[nearest_levels(A, *c)[0] for c in cands]))
            res = {g: box.search([u], box.win[g][0], box.win[g][1], m, 200000) for g in lv}
            out['minimizers tested'] += 1
            lr2 = sorted(set().union(*[nearest_levels_loop(A, *c) for c in cands]))
            r2 = [box.search([u], box.win[g][0], box.win[g][1], m, 200000) for g in lr2]
            out['R2 works' if any(r2) else 'R2 capped' if any(r is None for r in r2) else 'R2 FAILS'] += 1
            if any(r2):
                rad = None
                for rr in range(0, 6):
                    res_r = [search_near(box, u, g, m, v[0], rr) for g in lr2]
                    if any(res_r):
                        rad = rr
                        break
                out[f'R2 radius (trit and earlier flips near the outermost site): '
                    f'{rad if rad is not None else ">5 or capped"}'] += 1
            if any(res.values()):
                out['outermost site works'] += 1
                continue
            if any(r is None for r in res.values()):
                out['outermost site unresolved (capped)'] += 1
                continue
            out['OUTERMOST SITE FAILS (exhausted)'] += 1
            alt = []
            for d in DIRS[1:]:
                _, c2 = outermost(A, box.sh, d)
                l2 = set().union(*[nearest_levels(A, *c)[0] for c in c2])
                if any(box.search([u], box.win[g][0], box.win[g][1], m, 200000) for g in l2):
                    alt.append(d)
            lev = {g: box.search([u], box.win[g][0], box.win[g][1], m, 200000) for g in range(2, N, 2)}
            out['  another direction works' if alt else '  NO DIRECTION WORKS'] += 1
            out['  some level works' if any(lev.values()) else '  no level works'] += 1
            notes.append({'kind': 'locality', 'T': hexs(T), 'm': m, 'site': v[0], 'levels': lv,
                          'dirs_ok': alt, 'levels_ok': [g for g, r in lev.items() if r],
                          'loops': len(A['loops']), 'E': A['E'], 'thr': A['thr'],
                          'enc': A['X_ca'] / 4})
    print(f'  {time.time() - t0:.0f}s')
    for k, v in sorted(out.items()):
        print(f'  {k}: {v}')
    print('  enclosure count at minimizers:', dict(sorted(encs.items())))
    print('  enclosure count at the improving trit:', dict(sorted(trit_enc.items())))
    if mode == 'iso':
        walk_test(box, [box.encode(t) for t in seeds], seed)
    if notes:
        path = f'six_out/stress_{a}x{b}x{N}_{mode}.json'
        json.dump(notes, open(path, 'w'), indent=1)
        print('  notes written to', path)


if __name__ == '__main__':
    a, b, N = map(int, sys.argv[1:4])
    run(a, b, N, sys.argv[4], int(sys.argv[5]), int(sys.argv[6]) if len(sys.argv) > 6 else 1)
