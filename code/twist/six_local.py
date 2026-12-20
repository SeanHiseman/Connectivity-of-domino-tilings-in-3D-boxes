"""Locality (notes/LOOPS.md section 3): is an improving move found at an outermost point of the loops?

    python -B six_local.py a b N [pot]        pot = b (default) or b2

Reads six_out/six_axbxN.jsonl (six_frontier.py).  For every flip component X that is not
done for the potential:
  1. enumerate X by flips from its stored minimizer with landscape.moves, and recompute
     its size, least tiling and minimum here (independent of the sweep);
  2. for every minimizer T of X: find the vertex of the crossing loops maximizing
     3x + 2y (tie-break x, then the pair), the crossing level nearest to it along its
     curve, and search the four floors of the two pairs around that level with every
     other domino frozen: flips, one trit, flips.  Success = a tiling with smaller
     potential than m(X).  Also record the strict form (flips then one trit, no flips
     after), other directions and other levels when the first choice fails;
  3. record the enclosure count enc = (sum of cycle-arc cross terms)/4 before and after
     every improving window trit, and whether enc is constant on X.
"""
from collections import Counter, defaultdict
import json
import sys
import time

import landscape as ls
from six_loops import Shape, analyse, loop_vertices, nearest_levels, nearest_levels_loop, far_levels_loop

DIRS = [(3, 2), (2, 3), (-3, 2), (-2, 3), (3, -2), (2, -3), (-3, -2), (-2, -3)]


def pot_of(t, s, N, which):
    """(E, -O) or (E, -O - through), computed from the partner array."""
    up = [[t[p + s * z] == p + s * (z + 1) for p in range(s)] for z in range(N - 1)]
    E = sum(up[g - 1][p] for g in range(2, N, 2) for p in range(s))
    O = sum(up[g - 1][p] for g in range(1, N, 2) for p in range(s))
    if which == 'b':
        return (E, -O)
    thr = sum(up[g - 1][p] and up[g + 1][p] for g in range(2, N - 2, 2) for p in range(s))
    return (E, -O - thr)


def closure(starts, squares, cap):
    seen = set(starts)
    todo = list(starts)
    while todo:
        for _, u in ls.moves(todo.pop(), squares, []):
            if u not in seen:
                seen.add(u)
                todo.append(u)
                if len(seen) > cap:
                    return None
    return seen


class Box:
    def __init__(self, a, b, N, which):
        self.a, self.b, self.N, self.s, self.which = a, b, N, a * b, which
        _, self.pos, _, self.squares, self.hexes = ls.setup(a, b, N)
        self.sh = Shape(a, b, N)
        self.win = {}
        for g in range(2, N, 2):
            fl = range(g - 2, g + 2)
            self.win[g] = ([c for c in self.squares if all(self.pos[i][2] in fl for i in c)],
                           [h for h in self.hexes if all(self.pos[i][2] in fl for i in h)])

    def pot(self, t):
        return pot_of(t, self.s, self.N, self.which)

    def enc(self, t):
        return analyse(t, self.sh)['X_ca'] / 4

    def window(self, T, g, m, cap=500000):
        """Flips, one trit, flips inside floors g-2..g+1, everything else frozen.

        One best-first search over (tiling, trit used) ordered by (potential, trit used
        first).  Returns (True, strict, [(S, S2, end)]) at the first tiling after a trit
        with potential below m, (False, False, []) if the whole search space is exhausted
        without one, and None if the cap is reached first.  Trits do not change E or O, so
        the strict form (no flips after the trit) can only hold through flips before it."""
        from heapq import heappop, heappush
        sq, hx = self.win[g]
        prev = {(T, 0): None}
        heap, n = [(self.pot(T), 0, 0, T)], 0
        while heap:
            v, negph, _, u = heappop(heap)
            ph = -negph
            if ph == 1 and v < m:
                node = (u, 1)
                while prev[node][1] == 1:
                    node = prev[node]
                S2 = node[0]
                S = prev[node][0]
                return True, self.pot(S2) < m, [(S, S2, u)]
            nxt = [(w, ph) for _, w in ls.moves(u, sq, [])]
            if ph == 0:
                nxt += [(w, 1) for _, w in ls.moves(u, [], hx)]
            for node in nxt:
                if node not in prev:
                    prev[node] = (u, ph)
                    n += 1
                    heappush(heap, (self.pot(node[0]), -node[1], n, node[0]))
            if len(prev) > cap:
                return None
        return False, False, []


def window_near(box, T, g, m, v, r, after_local, cap=300000):
    """Like Box.window, but the trit and the flips before it use only cubes whose base site is
    within Chebyshev distance r of site v; flips after the trit anywhere in the window
    (after_local False) or also within r (after_local True).  Returns True/False/None."""
    from heapq import heappop, heappush
    sq, hx = box.win[g]
    vx, vy = box.sh.xy(v)
    near = lambda c: all(max(abs(box.pos[i][0] - vx), abs(box.pos[i][1] - vy)) <= r for i in c)
    sq_n, hx_n = [c for c in sq if near(c)], [c for c in hx if near(c)]
    prev = {(T, 0): None}
    heap, n = [(box.pot(T), 0, 0, T)], 0
    while heap:
        val, negph, _, u = heappop(heap)
        ph = -negph
        if ph == 1 and val < m:
            return True
        nxt = [(w, 0) for _, w in ls.moves(u, sq_n, hx_n) if _ == 'f'] if ph == 0 else \
              [(w, 1) for _, w in ls.moves(u, sq_n if after_local else sq, [])]
        if ph == 0:
            nxt += [(w, 1) for _, w in ls.moves(u, [], hx_n)]
        for node in nxt:
            if node not in prev:
                prev[node] = (u, ph)
                n += 1
                heappush(heap, (box.pot(node[0]), -node[1], n, node[0]))
        if len(prev) > cap:
            return None
    return False


def outermost(A, sh, d):
    V = loop_vertices(A)
    key = lambda v: (d[0] * sh.xy(v[0])[0] + d[1] * sh.xy(v[0])[1], d[0] * sh.xy(v[0])[0], v[1])
    top = max(key(v) for v in V)
    cands = [v for v in V if key(v)[:2] == top[:2]]       # same site, all pairs
    return max(cands, key=key), cands


_BOX = {}


def component(args):
    """The locality test on one flip component (run in a worker process)."""
    a, b, N, which, r, limit_min, horizontal = args
    if (a, b, N, which) not in _BOX:
        _BOX[a, b, N, which] = Box(a, b, N, which)
    box = _BOX[a, b, N, which]
    cache = {}

    def window(T, g, m):
        if (g, T) not in cache:
            res = box.window(T, g, m)
            if res is None:
                cache[g, T] = None
            else:
                for u in closure([T], box.win[g][0], 10 ** 7):
                    cache[g, u] = res
        return cache[g, T]
    out, enc_steps, notes = Counter(), Counter(), []
    m_dump = tuple(r['m'][which][0])
    T0 = bytes.fromhex(r['m'][which][1])
    out['components'] += 1
    if r['size'] > 1_000_000:
        # too large to enumerate: test the sweep's least minimizer only, trusting m from the sweep
        assert box.pot(T0) == m_dump
        m, mins = m_dump, [T0]
        out['X too large: stored minimizer only'] += 1
    else:
        X = closure([T0], box.squares, 2_000_000)
        assert X is not None and len(X) == r['size'], ('size', len(X or ()), r['size'])
        assert min(X).hex() == r['id'], 'least tiling differs'
        pots = {t: box.pot(t) for t in X}
        m = min(pots.values())
        assert m == m_dump, ('minimum', m, m_dump)
        mins = sorted(t for t in X if pots[t] == m)
        encs = {box.enc(t) for t in X} if len(X) <= 20000 else None
        out['enc constant on X' if encs is not None and len(encs) == 1 else
            'enc varies on X' if encs is not None else 'enc not checked (large X)'] += 1
    out['minimizers'] += len(mins)
    for T in mins[:limit_min]:
        A = analyse(T, box.sh)
        v, cands = outermost(A, box.sh, DIRS[0])
        levels, dist = nearest_levels(A, *v)
        res = {g: window(T, g, m) for g in levels}
        ok = [g for g in levels if res[g] and res[g][0]]
        strict = [g for g in levels if res[g] and res[g][1]]
        out['tested'] += 1
        out['nearest level tie' if len(levels) > 1 else 'nearest level unique'] += 1
        if any(res[g] is None for g in levels):
            out['window search capped'] += 1
        lv_r2 = sorted(set().union(*[nearest_levels_loop(A, *c) for c in cands]))
        r2 = {g: window(T, g, m) for g in lv_r2}
        for g in lv_r2:
            if r2[g] and r2[g][0]:
                S, S2, _ = r2[g][2][0]
                sites = {i % box.s for i in range(len(S)) if S[i] != S2[i]}
                vx, vy = box.sh.xy(v[0])
                dist = min(abs(vx - box.sh.xy(q)[0]) + abs(vy - box.sh.xy(q)[1]) for q in sites)
                out[f'R2 trit: base distance to the outermost site {min(dist, 4)}{"+" if dist >= 4 else ""}'] += 1
                out['R2: flips needed before the trit' if S != T else 'R2: trit directly at the minimizer'] += 1
                break
        if horizontal:
            for after_local in (False, True):
                tag = 'B (after-flips local too)' if after_local else 'A (after-flips anywhere in window)'
                best = None
                for rad in range(0, max(box.a, box.b)):
                    rs = [window_near(box, T, g, m, v[0], rad, after_local) for g in lv_r2]
                    if any(rs):
                        best = rad
                        break
                out[f'radius {tag}: ' + (str(best) if best is not None else 'none')] += 1
        out['R2 (vertical runs free) works' if any(w and w[0] for w in r2.values()) else
            'R2 unresolved (capped)' if any(w is None for w in r2.values()) else 'R2 FAILS'] += 1
        if not any(w and w[0] for w in r2.values()) and not any(w is None for w in r2.values()):
            notes.append({'kind': 'R2 fails', 'comp': r['id'], 'T': T.hex(), 'm': m, 'site': v[0],
                          'levels': lv_r2})
        lv_r3 = sorted(set().union(*[far_levels_loop(A, *c) for c in cands]))
        r3 = {g: window(T, g, m) for g in lv_r3}
        out['R3 (far end of run) works' if any(w and w[0] for w in r3.values()) else
            'R3 unresolved (capped)' if any(w is None for w in r3.values()) else 'R3 FAILS'] += 1
        out['run at outermost site' if lv_r2 != sorted(set().union(*[nearest_levels(A, *c)[0] for c in cands]))
            else 'no run at outermost site'] += 1
        lv_site = sorted(set().union(*[nearest_levels(A, *c)[0] for c in cands]))
        site_res = {g: window(T, g, m) for g in lv_site}
        site_ok = [g for g in lv_site if site_res[g] and site_res[g][0]]
        if not site_ok and any(site_res[g] is None for g in lv_site):
            out['outermost site unresolved (capped)'] += 1
        out['outermost site has several pairs' if len(cands) > 1 else 'outermost site in one pair'] += 1
        site_fail = not site_ok and all(site_res[g] is not None for g in lv_site)
        if site_ok:
            out['some pair at the outermost site works'] += 1
        if site_fail:
            out['NO PAIR AT THE OUTERMOST SITE WORKS'] += 1
            out['  site rule fails with a vertical run at the nearest end' if lv_r2 != lv_site
                else '  SITE RULE FAILS WITHOUT A RUN'] += 1
            out['  R3 works there' if any(w and w[0] for w in r3.values()) else '  R3 does not work there'] += 1
            alt2 = []
            for d in DIRS[1:]:
                _, c2 = outermost(A, box.sh, d)
                lv = set().union(*[nearest_levels(A, *c)[0] for c in c2])
                if any((w := window(T, g, m)) and w[0] for g in lv):
                    alt2.append(d)
            anyg2 = {g: window(T, g, m) for g in range(2, N, 2)}
            out['  site rule: another direction works' if alt2 else '  SITE RULE: NO DIRECTION WORKS'] += 1
            out['  some level works' if any(w and w[0] for w in anyg2.values()) else
                '  some level unresolved (capped)' if any(w is None for w in anyg2.values()) else
                '  NO LEVEL WORKS (exhausted)'] += 1
            if not alt2:
                notes.append({'kind': 'site rule fails in every direction', 'comp': r['id'],
                              'T': T.hex(), 'm': m, 'site': v[0], 'levels_tried': lv_site,
                              'levels_ok': [g for g, w in anyg2.items() if w and w[0]]})
        if ok:
            out['canonical window works'] += 1
            out['strict form (no flips after trit) works' if strict else 'needs flips after trit'] += 1
            if len(levels) == 1 or len(ok) == len(levels):
                out['works at every nearest level'] += 1
            for S, S2, best in res[ok[0]][2][:200]:
                e0, e1 = box.enc(S), box.enc(S2)
                dE = box.pot(best)[0] < m[0]
                enc_steps[('E drops' if dE else 'E same', 'enc down' if e1 < e0 else 'enc up' if e1 > e0
                           else 'enc same', '|enc| down' if abs(e1) < abs(e0) else '|enc| up'
                           if abs(e1) > abs(e0) else '|enc| same')] += 1
        else:
            if any(res[g] is None for g in levels):
                out['canonical window unresolved (capped)'] += 1
                continue
            out['CANONICAL WINDOW FAILS'] += 1
            alt = []
            for d in DIRS[1:]:
                v2, _ = outermost(A, box.sh, d)
                lv2, _ = nearest_levels(A, *v2)
                if any((w := window(T, g, m)) and w[0] for g in lv2):
                    alt.append(d)
            anyg = [g for g in range(2, N, 2) if (w := window(T, g, m)) and w[0]]
            out['another direction works' if alt else 'no direction works'] += 1
            out['some level works' if anyg else 'NO LEVEL WORKS'] += 1
            notes.append({'comp': r['id'], 'T': T.hex(), 'm': m, 'vertex': v, 'levels': levels,
                          'dirs_ok': alt, 'levels_ok': anyg, 'loops': len(A['loops']),
                          'E': A['E'], 'thr': A['thr'], 'enc': A['X_ca'] / 4})
    return out, enc_steps, notes


def run(a, b, N, which='b', limit_min=50, procs=10, horizontal=False):
    from multiprocessing import Pool
    recs = [json.loads(l) for l in open(f'six_out/six_{a}x{b}x{N}.jsonl')]
    todo = [(a, b, N, which, r, limit_min, horizontal) for r in recs if r['m'][which][0][0] > 0]
    out, enc_steps, notes = Counter(), Counter(), []
    t0 = time.time()
    with Pool(procs) as pool:
        for o, e, n in pool.imap_unordered(component, todo):
            out.update(o)
            enc_steps.update(e)
            notes.extend(n)
    print(f'{a}x{b}x{N} potential {which}: {time.time() - t0:.0f}s')
    for k, v in sorted(out.items()):
        print(f'  {k}: {v}')
    print('  improving window trits (first 200 per minimizer):')
    for k, v in sorted(enc_steps.items()):
        print(f'    {k}: {v}')
    if notes:
        path = f'six_out/local_fail_{a}x{b}x{N}_{which}.json'
        json.dump(notes, open(path, 'w'), indent=1)
        print('  failures written to', path)
    return out, notes


if __name__ == '__main__':
    a, b, N = map(int, sys.argv[1:4])
    run(a, b, N, 'b2' if 'b2' in sys.argv else 'b', horizontal='horizontal' in sys.argv)
