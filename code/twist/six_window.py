"""Direct test of the local statement LP1 on four-floor windows taken from six-floor data.

    python -B six_window.py a b N [all]

LP1.  Let R be four floors 0..3 over an a x b base with holes H0 in floor 0 and H3 in
floor 3.  Pair (0,1) and (2,3).  For a tiling T of R minus the holes let D count the
verticals from floor 1 to 2 and O those inside the pairs.  Seen from above, the curves of
each pair end at middle crossings or at holes (a hole is a crossing out of R).  Let v be
the vertex of these arcs (and of through sites: hole below and middle crossing, or
middle crossing and hole above) maximizing 3x + 2y.  If T minimizes (D, -O) over its flip
component in R and the end of v's arc nearest to v is a middle crossing, then flips, one
trit and flips inside R lead to a tiling with smaller (D, -O).

LP1 for all hole sets implies P_N for the potential b at every height: at a global
b-minimizer the window around the level nearest to the outermost loop vertex satisfies
its hypothesis, and window moves change b exactly as they change (D, -O).

Windows tested: every tiling S of every flip component that is not done for b, cut at
every crossing level (with 'all': also every tiling of the done components with at most
200000 tilings).  For each distinct window flip component (holes, least window tiling)
every minimizer is tested.
"""
from collections import Counter
import json
import sys
import time

import landscape as ls
from six_loops import analyse
from six_local import Box, closure, outermost, DIRS


def window_vertices(A, g):
    """Arc vertices and through sites of the two pairs around level g, with their arcs."""
    js = (g // 2 - 1, g // 2)
    V = []
    for j in js:
        P = A['pairs'][j]
        for arc in P['arcs']:
            V.extend((p, j, tuple(arc)) for p in arc)
        V.extend((p, j, None) for p in P['through'])
    return V


def nearest_end(A, sh, v, g):
    """'mid', 'hole' or 'tie' for the end of v's arc nearest to v (window level g)."""
    p, j, arc = v
    if arc is None:
        return 'mid-through'               # through site: middle crossing and a hole in one column
    i = arc.index(p)
    kinds = []
    for e, dist in ((arc[0], i), (arc[-1], len(arc) - 1 - i)):
        lvl = 2 * j if A['dn'][2 * j][e] else 2 * j + 2
        if lvl != g:
            kinds.append((dist, 'hole'))
        else:
            other = g // 2 if j == g // 2 - 1 else g // 2 - 1     # the other pair of the window
            thr = e in A['pairs'][other]['through']
            kinds.append((dist, 'mid-through' if thr else 'mid'))
    best = min(dd for dd, _ in kinds)
    ks = {k for dd, k in kinds if dd == best}
    return ks.pop() if len(ks) == 1 else 'tie'


def run(a, b, N, include_done=False):
    box = Box(a, b, N, 'b')
    sh = box.sh
    recs = [json.loads(l) for l in open(f'six_out/six_{a}x{b}x{N}.jsonl')]
    sources = [r for r in recs if r['m']['b'][0][0] > 0 and r['size'] <= 300000]
    print('  skipped not-done components over 300000 tilings:',
          sum(r['m']['b'][0][0] > 0 and r['size'] > 300000 for r in recs))
    if include_done:
        sources += [r for r in recs if r['m']['b'][0][0] == 0 and r['size'] <= 200000]
    seen = set()
    out = Counter()
    fails = []
    t0 = time.time()
    for r in sources:
        X = closure([bytes.fromhex(r['m']['b'][1])], box.squares, 2_000_000)
        for S in X:
            for g in range(2, N, 2):
                if (g, S) in seen:
                    continue
                sq, hx = box.win[g]
                W = closure([S], sq, 500000)
                if W is None:
                    out['window component too large'] += 1
                    continue
                for u in W:
                    seen.add((g, u))      # every member identifies the same window component
                pots = {u: box.pot(u) for u in W}
                m = min(pots.values())
                out['window components'] += 1
                for T in (u for u in W if pots[u] == m):
                    A = analyse(T, sh)
                    V = window_vertices(A, g)
                    out['window minimizers'] += 1
                    if not V:
                        out['no arcs in window'] += 1
                        continue
                    key3 = lambda v: (3 * sh.xy(v[0])[0] + 2 * sh.xy(v[0])[1], sh.xy(v[0])[0], v[1])
                    v = max(V, key=key3)
                    kind = nearest_end(A, sh, v, g)
                    out[f'outermost nearest end: {kind}'] += 1
                    if kind == 'hole':
                        continue
                    kind_tag = f' [{kind}]'
                    res = box.window(T, g, m)
                    if res is None:
                        out['search capped' + kind_tag] += 1
                    elif res[0]:
                        out['LP1 holds' + kind_tag] += 1
                        out['strict form holds' if res[1] else 'needs flips after trit'] += 1
                    else:
                        out['LP1 FAILS' + kind_tag] += 1
                        H0 = [p for p in range(box.s) if A['dn'][g - 2][p]]
                        H3 = [p for p in range(box.s) if A['up'][g + 1][p]]
                        fails.append({'T': T.hex(), 'g': g, 'm': m, 'H0': H0, 'H3': H3,
                                      'vertex': v[:2], 'nearest': kind, 'D': A['E'],
                                      'src_comp': r['id'], 'src_done': r['m']['b'][0][0] == 0})
    print(f'{a}x{b}x{N}: {time.time() - t0:.0f}s, sources {len(sources)} components')
    for k, v in sorted(out.items()):
        print(f'  {k}: {v}')
    if fails:
        path = f'six_out/lp1_fail_{a}x{b}x{N}.json'
        json.dump(fails, open(path, 'w'), indent=1)
        print('  failures written to', path)
    return out, fails


if __name__ == '__main__':
    a, b, N = map(int, sys.argv[1:4])
    run(a, b, N, 'all' in sys.argv)
