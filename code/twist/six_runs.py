"""Which levels of the vertical run at the outermost site give an improving window?

    python -B six_runs.py a b N

For every minimizer (as in six_local.py) whose outermost site (3x + 2y) has a vertical run
at the nearest end (rule R2 adds levels), list the run's levels in order from the near end
and record which positions work: near end, interior, far end.  Window search as in
six_local.Box.window (flips, one trit, flips; four floors; rest frozen).
"""
from collections import Counter
from multiprocessing import Pool
import json
import sys

from six_local import Box, closure, outermost, DIRS
from six_loops import analyse, run_levels

_B = {}


def ordered_runs(A, p, j):
    """For vertex (p, j): list of runs, each the crossing levels in order from v outward."""
    P = A['pairs'][j]
    if p in P['through']:
        return [run_levels(A, p, 2 * j, -1), run_levels(A, p, 2 * j + 2, 1)]
    for arc in P['arcs']:
        if p in arc:
            i = arc.index(p)
            ends = [(i, arc[0]), (len(arc) - 1 - i, arc[-1])]
            best = min(d for d, _ in ends)
            return [run_levels(A, e, 2 * j, -1) if A['dn'][2 * j][e] else run_levels(A, e, 2 * j + 2, 1)
                    for d, e in ends if d == best]
    raise ValueError


def comp(args):
    a, b, N, r = args
    if (a, b, N) not in _B:
        _B[a, b, N] = Box(a, b, N, 'b')
    box = _B[a, b, N]
    out = Counter()
    T0 = bytes.fromhex(r['m']['b'][1])
    m = tuple(r['m']['b'][0])
    if r['size'] > 1_000_000:
        mins = [T0]
    else:
        X = closure([T0], box.squares, 2_000_000)
        mins = sorted(t for t in X if box.pot(t) == m)[:50]
    for T in mins:
        A = analyse(T, box.sh)
        v, cands = outermost(A, box.sh, DIRS[0])
        runs = [run for c in cands for run in ordered_runs(A, *c)]
        runs = [run for run in runs if len(run) > 1]
        if not runs:
            continue
        for run in runs:
            res = [box.window(T, g, m) for g in run]
            ok = [bool(w and w[0]) for w in res]
            pos = []
            if ok[0]:
                pos.append('near')
            if any(ok[1:-1]):
                pos.append('interior')
            if ok[-1]:
                pos.append('far')
            out[f'run of {len(run)} levels: works at ' + ('+'.join(pos) if pos else 'NONE')] += 1
            if any(w is None for w in res) and not any(ok):
                out['capped'] += 1
    return out


def main(a, b, N):
    recs = [json.loads(l) for l in open(f'six_out/six_{a}x{b}x{N}.jsonl')]
    todo = [(a, b, N, r) for r in recs if r['m']['b'][0][0] > 0]
    out = Counter()
    with Pool(10) as pool:
        for o in pool.imap_unordered(comp, todo):
            out.update(o)
    print(f'{a}x{b}x{N}:', dict(sorted(out.items())))


if __name__ == '__main__':
    main(*map(int, sys.argv[1:4]))
