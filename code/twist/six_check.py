"""Second, independent check of P_N: replayable certificates for every component not done.

    python -B six_check.py a b N [cap [procs]]   components over cap tilings (default 10^6)
                       are not enumerated: their stored minimizers and minima are used

Uses only landscape.moves and its own potential code; from six_frontier.py it takes only
the list of components (six_out/six_axbxN.jsonl) and one member of each.  For every
component X not done for some potential P in (b, b2, c, a):
  * enumerate X by flips, check its size and least tiling against the dump;
  * compute m_P(X) here;
  * search, from the trits leaving X, best first over flips for a tiling with P < m_P(X);
  * replay the certificate (S in X, trit S -> S', flips S' -> ... -> S'') move by move.
A component with no certificate is reported as unresolved (not as a failure: the search
is capped).  Certificates go to six_out/cert_axbxN.jsonl.
"""
from heapq import heappop, heappush
import heapq
import json
import sys
import time

import landscape as ls


def pots(t, a, b, N):
    """Potentials from the list of vertical dominoes (independent of six_frontier.potentials)."""
    s = a * b
    cols = {}
    for i, j in enumerate(t):
        if j - i == s:                          # vertical from floor i//s to floor j//s
            cols.setdefault(i % s, set()).add(j // s)
    D = {g: 0 for g in range(1, N)}
    thr = 0
    for p, gaps in cols.items():
        for g in gaps:
            D[g] += 1
        thr += sum(1 for g in gaps if g % 2 == 0 and g + 2 in gaps)
    E = sum(v for g, v in D.items() if g % 2 == 0)
    O = sum(v for g, v in D.items() if g % 2 == 1)
    c = min((D[g], E, -O) for g in range(2, N, 2))
    return {'b': (E, -O), 'b2': (E, -O - thr), 'c': c, 'a': (D[2], -O)}


_SETUP = {}


def check_component(args):
    """All certificates for one component; returns (certs, unresolved, big)."""
    a, b, N, r, cap_x, cap_search = args
    if (a, b, N) not in _SETUP:
        _SETUP[a, b, N] = ls.setup(a, b, N)
    _, _, _, squares, hexes = _SETUP[a, b, N]
    certs, unresolved = [], []
    start = bytes.fromhex(r['m']['b'][1])
    big = r['size'] > cap_x
    if big:
        # too large to enumerate: start from the stored minimizers, m taken from the sweep
        X = {bytes.fromhex(v[1]) for v in r['m'].values()}
        sweep_m = {k: tuple(r['m'][k][0]) for k in ('b', 'b2', 'a') if k in r['m']}
        sweep_m['c'] = min(tuple(v[0]) for k, v in r['m'].items() if k.startswith('c'))
    else:
        X, stack = {start}, [start]
        while stack:
            for _, u in ls.moves(stack.pop(), squares, []):
                if u not in X:
                    X.add(u)
                    stack.append(u)
        assert len(X) == r['size'] and min(X).hex() == r['id'], 'component differs from dump'
    P = {t: pots(t, a, b, N) for t in X}
    for k in ('b', 'b2', 'c', 'a'):
        if big and k not in sweep_m:
            continue
        m = sweep_m[k] if big else min(P[t][k] for t in X)
        if m[0] == 0:
            continue
        # best-first search over flips, seeded first with the trits out of the minimizers of X,
        # then (if that fails) with every trit target of X
        cert = None
        for stage in ('minimizers', 'all'):
            sources = [t for t in X if P[t][k] == m] if stage == 'minimizers' else list(X)
            src_of = {}
            for S in sorted(sources):
                for _, S2 in ls.moves(S, [], hexes):
                    src_of.setdefault(S2, S)
            prev = {S2: None for S2 in src_of}
            heap = [(pots(S2, a, b, N)[k], i, S2) for i, S2 in enumerate(src_of)]
            heapq.heapify(heap)
            n = len(heap)
            while heap and len(prev) < cap_search:
                v, _, u = heappop(heap)
                if v < m:
                    path = [u]
                    while prev[path[-1]] is not None:
                        path.append(prev[path[-1]])
                    cert = (src_of[path[-1]], path[::-1], v)
                    break
                for _, w in ls.moves(u, squares, []):
                    if w not in prev:
                        prev[w] = u
                        n += 1
                        heappush(heap, (pots(w, a, b, N)[k], n, w))
            if cert:
                break
        if cert is None:
            unresolved.append((k, r['id'][:16], m))
            continue
        S, path, v = cert
        assert S in X and any(w == path[0] for _, w in ls.moves(S, [], hexes))
        for x, y in zip(path, path[1:]):
            assert any(w == y for _, w in ls.moves(x, squares, []))
        assert pots(path[-1], a, b, N)[k] == v < m
        certs.append({'comp': r['id'], 'pot': k, 'm': m, 'S': S.hex(),
                      'path': [x.hex() for x in path], 'end': v})
    return certs, unresolved, big


def main(a, b, N, cap_x=1_000_000, procs=10, cap_search=2_000_000):
    from multiprocessing import Pool
    recs = [json.loads(l) for l in open(f'six_out/six_{a}x{b}x{N}.jsonl')]
    todo = [r for r in recs if r['m']['b'][0][0] > 0 or r['m']['a'][0][0] > 0
            or min(v[0] for k, v in r['m'].items() if k.startswith('c'))[0] > 0]
    t0 = time.time()
    certs, unresolved, nbig = [], [], 0
    with Pool(procs) as pool:
        for c, u, big in pool.imap_unordered(check_component, [(a, b, N, r, cap_x, cap_search) for r in todo]):
            certs += c
            unresolved += u
            nbig += big
    for u in unresolved:
        print('  UNRESOLVED', *u)
    with open(f'six_out/cert_{a}x{b}x{N}.jsonl', 'w') as f:
        for c in certs:
            f.write(json.dumps(c) + '\n')
    print(f'{a}x{b}x{N}: {len(todo)} components checked, {len(certs)} certificates replayed, '
          f'{len(unresolved)} unresolved, {time.time() - t0:.0f}s; {nbig} components over {cap_x} tilings '
          f'not enumerated (started from stored minimizers, m from the sweep)')


if __name__ == '__main__':
    main(*map(int, sys.argv[1:4]), *(int(v) for v in sys.argv[4:6]))
