"""Flip components of an a x b x N box (N even), with the six-floor potentials and trit edges.

    python -B six_frontier.py a b N [brute] [dump]

Floors are paired (0,1), (2,3), ...  D_g counts verticals between floors g-1 and g.
E = sum of D_g over even g (crossings), O = sum over odd g (verticals inside pairs).
A through site is a column with verticals at both gaps 2j and 2j+2 (pair j isolated
by crossings above and below).  Potentials, minimized lexicographically over each
flip component:
  b    (E, -O)
  b2   (E, C),  C = k*ab - O - through, stored as (E, -O - through)
  a    (D_2, -O)
  c    min over even g of (D_g, E, -O); stored per gap as c2, c4, ...
A component is done for a potential when the first entry of its minimum is 0.
P_N for a potential: every component not done has a trit edge to a component with
strictly smaller minimum.

Method: the sweep of cut4.profile (prefix groups by flip connectivity, trit links kept
as edges), generalized to N floors.  Each group keeps, per potential, the least
(score, partial tiling).  Lexicographic order is translation invariant and extension
by common choices preserves the order of partial tilings, so the stored pair is the
minimum over the completed component and its least minimizer.  Through sites need the
verticals of the current column: for b2 the group keeps one minimum per set of even
gaps already holding a vertical in the current column, collapsed when the column ends.
The brute option recomputes everything from landscape.tilings and landscape.moves.
"""
from collections import Counter, defaultdict
from functools import cache
import json
import sys
import time

import landscape as ls
from count import count


def keys(N):
    return ['b', 'a'] + [f'c{g}' for g in range(2, N, 2)]


def deltas(g, N):
    """Score increments, per potential in keys(N), of one vertical at gap g."""
    E, O = (1, 0) if g % 2 == 0 else (0, 1)
    out = [(E, -O), (int(g == 2), -O)]
    out += [(int(g == h), E, -O) for h in range(2, N, 2)]
    return out


def add(u, v):
    return tuple(x + y for x, y in zip(u, v))


def potentials(t, a, b, N):
    """All potentials of a full tiling (used by brute and by the checks)."""
    s = a * b
    D = [0] * N
    vert = [[False] * N for _ in range(s)]
    for i in range(s * (N - 1)):
        if t[i] == i + s:
            g = i // s + 1
            D[g] += 1
            vert[i % s][g] = True
    E = sum(D[g] for g in range(2, N, 2))
    O = sum(D[g] for g in range(1, N, 2))
    thr = sum(vert[p][g] and vert[p][g + 2] for p in range(s) for g in range(2, N - 2, 2))
    out = {'b': (E, -O), 'b2': (E, -O - thr), 'a': (D[2], -O)}
    for g in range(2, N, 2):
        out[f'c{g}'] = (D[g], E, -O)
    return out


def profile(a, b, N, log=False, sweep='y'):
    """sweep 'y': cross-section a x N, tracks b2.  sweep 'z': cross-section a x b, no b2."""
    n, pos, _, squares, hexes = ls.setup(a, b, N)
    s = a * b
    K = keys(N)
    black = sorted((i for i, p in enumerate(pos) if sum(p) % 2 == 0),
                   key=(lambda i: (pos[i][1], pos[i][0], pos[i][2])) if sweep == 'y'
                   else (lambda i: (pos[i][2], pos[i][1], pos[i][0])))
    order = {p: i for i, p in enumerate(black)}
    nb = [[q for q, v in enumerate(pos) if sum(abs(x - y) for x, y in zip(pos[p], v)) == 1]
          for p in black]
    required = [0]
    for i in range(len(black)):
        future = {q for row in nb[i + 1:] for q in row}
        required.append(sum(1 << q for q in range(n) if q not in order and q not in future))

    @cache
    def choices(i, used):
        if i == len(black):
            return (None,)
        return tuple(q for q in nb[i] if not used >> q & 1
                     and not required[i + 1] & ~(used | (1 << q))
                     and choices(i + 1, used | (1 << q)))

    start = [[] for _ in black]
    for c in squares + hexes:
        st = sorted((order[p], c[j - 1], c[(j + 1) % len(c)]) for j, p in enumerate(c) if p in order)
        start[st[0][0]].append(tuple(st) + ((-1,) if len(c) == 6 else ()))
    dl = {g: deltas(g, N) for g in range(1, N)}
    zero = bytes(n)
    init_vals = tuple(((0,) * len(dl[1][k]), zero) for k in range(len(K)))
    # state: used, weight, vals (per potential (score, rep)), b2 {info: (score, rep)}, least tiling
    states = [(0, 1, init_vals, {0: ((0, 0), zero)}, zero)]
    links = {}
    col_prev = None
    t0 = time.time()
    peak = 0
    for i, p in enumerate(black):
        col = pos[p][:2]
        if sweep == 'y' and col != col_prev:
            states = [(u, w, v, {0: min(b2.values())}, t) for u, w, v, b2, t in states]
            col_prev = col
        child, rows = [], []
        for used, w, vals, b2, t in states:
            ch = {}
            for q in choices(i, used):
                ch[q] = len(rows)

                def ext(x):
                    y = bytearray(x)
                    y[p], y[q] = q, p
                    return bytes(y)
                if abs(p - q) == s:
                    g = max(pos[p][2], pos[q][2])
                    d = dl[g]
                    nv = tuple((add(sc, d[k]), ext(r)) for k, (sc, r) in enumerate(vals))
                    nb2 = {}
                    for info, (sc, r) in b2.items():
                        if g % 2 == 0:
                            thr = 1 if sweep == 'y' and g >= 4 and info >> (g - 2) & 1 else 0
                            key, val = info | (1 << g), ((sc[0] + 1, sc[1] - thr), ext(r))
                        else:
                            key, val = info, ((sc[0], sc[1] - 1), ext(r))
                        if key not in nb2 or val < nb2[key]:
                            nb2[key] = val
                else:
                    nv = tuple((sc, ext(r)) for sc, r in vals)
                    nb2 = {info: (sc, ext(r)) for info, (sc, r) in b2.items()}
                rows.append((used | (1 << q), w, nv, nb2, ext(t)))
            child.append(ch)
        parent = list(range(len(rows)))
        pending = defaultdict(set)
        for label in start[i]:
            _, u, v = label[0]
            pending[label[1:]].update((c[u], c[v]) for c in child if u in c and v in c)
        for label, pairs in links.items():
            if label[0] != -1 and label[0][0] == i:
                _, u, v = label[0]
                out = pending[label[1:]]
                for x, y in pairs:
                    l, r = child[x], child[y]
                    if u in l and v in r:
                        out.add((l[u], r[v]))
            else:
                out = pending[label]
                for x, y in pairs:
                    l, r = child[x], child[y]
                    for q in l:
                        if q in r:
                            out.add((l[q], r[q]))
        for x, y in pending.pop((), ()):
            parent[ls.find(parent, x)] = ls.find(parent, y)
        states, index, new = [], {}, []
        for j, row in enumerate(rows):
            k = index.setdefault(ls.find(parent, j), len(states))
            new.append(k)
            if k == len(states):
                states.append(row)
            else:
                used, w, vals, b2, t = states[k]
                u2, w2, vals2, b22, t2 = row
                assert used == u2
                mb = dict(b2)
                for key, val in b22.items():
                    if key not in mb or val < mb[key]:
                        mb[key] = val
                states[k] = (used, w + w2, tuple(map(min, vals, vals2)), mb, min(t, t2))
        links = {label: {(new[x], new[y]) for x, y in pairs}
                 for label, pairs in pending.items() if pairs}
        peak = max(peak, len(states))
        if log and (i % 9 == 0 or i == len(black) - 1):
            print(f'  step {i + 1}/{len(black)}: {len(states)} groups, {len(rows)} rows, '
                  f'{sum(len(v) for v in links.values())} links, {time.time() - t0:.0f}s', flush=True)
    choices.cache_clear()
    assert set(links) <= {(-1,)}
    stats = {}
    for _, w, vals, b2, t in states:
        m = dict(zip(K, vals))
        if sweep == 'y':
            m['b2'] = min(b2.values())
        stats[t] = (w, m)
    edges = {tuple(sorted((states[x][4], states[y][4]))) for x, y in links.get((-1,), ())}
    return stats, edges, peak


def brute(a, b, N):
    _, _, _, squares, hexes = ls.setup(a, b, N)
    todo = set(ls.tilings(a, b, N))
    rep, stats = {}, {}
    K = keys(N) + ['b2']
    while todo:
        stack = [todo.pop()]
        group = [stack[0]]
        while stack:
            for _, u in ls.moves(stack.pop(), squares, []):
                if u in todo:
                    todo.remove(u)
                    stack.append(u)
                    group.append(u)
        r = min(group)
        m = {k: None for k in K}
        for t in group:
            for k, v in potentials(t, a, b, N).items():
                if m[k] is None or (v, t) < m[k]:
                    m[k] = (v, t)
        stats[r] = (len(group), m)
        for t in group:
            rep[t] = r
    edges = {tuple(sorted((r, rep[u]))) for t, r in rep.items() for _, u in ls.moves(t, [], hexes)}
    return stats, edges


def cmin(m, N):
    """Potential c: min over gaps of the stored (D_g, E, -O) minima."""
    return min(m[f'c{g}'] for g in range(2, N, 2))


def analyse(stats, edges, N):
    adj = defaultdict(set)
    for x, y in edges:
        if x != y:
            adj[x].add(y)
            adj[y].add(x)
    report = {}
    for k in [x for x in ('b', 'b2', 'c', 'a') if x == 'c' or x in next(iter(stats.values()))[1]]:
        sc = {t: (cmin(m, N) if k == 'c' else m[k])[0] for t, (_, m) in stats.items()}
        open_ = [t for t in sc if sc[t][0] > 0]
        bad = [t for t in open_ if not any(sc[u] < sc[t] for u in adj[t])]
        report[k] = (open_, bad, sc)
    return report, adj


def main(a, b, N, compare=False, dump=False, sweep='y'):
    t0 = time.time()
    stats, edges, peak = profile(a, b, N, log=True, sweep=sweep)
    total = sum(w for w, _ in stats.values())
    assert total == count(a, b, N), (total, count(a, b, N))
    print(f'{a}x{b}x{N}: {total} tilings, {len(stats)} flip components, {len(edges)} trit edges '
          f'(loops {sum(x == y for x, y in edges)}), peak {peak} groups, {time.time() - t0:.0f}s', flush=True)
    if compare:
        bs, be = brute(a, b, N)
        assert set(bs) == set(stats), 'component ids differ'
        for t in bs:
            assert bs[t][0] == stats[t][0], 'size differs'
            for k, v in bs[t][1].items():
                if k in stats[t][1]:
                    assert stats[t][1][k] == v, (k, v, stats[t][1][k])
        assert be == edges, 'edges differ'
        print('  brute force agrees: ids, sizes, all minima with least minimizers, edges')
    report, adj = analyse(stats, edges, N)
    for k, (open_, bad, sc) in report.items():
        print(f'  potential {k}: {len(open_)} components not done, {len(bad)} with no improving trit')
        for t in bad[:10]:
            print('    FAIL', stats[t][0], sc[t], 'neighbours', sorted(sc[u] for u in adj[t]))
    print('  minima of b over components not done:',
          sorted(Counter(sc for sc in (report['b'][2][t] for t in report['b'][0])).items()))
    if dump:
        path = f'six_{a}x{b}x{N}.jsonl'
        with open(path, 'w') as f:
            for t, (w, m) in stats.items():
                rec = {'id': t.hex(), 'size': w,
                       'm': {k: [list(v[0]), v[1].hex()] for k, v in m.items()},
                       'nbrs': sorted(u.hex() for u in adj[t])}
                f.write(json.dumps(rec) + '\n')
        print('  wrote', path)
    return stats, edges, report


if __name__ == '__main__':
    a, b, N = map(int, sys.argv[1:4])
    main(a, b, N, 'brute' in sys.argv, 'dump' in sys.argv, 'z' if 'zsweep' in sys.argv else 'y')
