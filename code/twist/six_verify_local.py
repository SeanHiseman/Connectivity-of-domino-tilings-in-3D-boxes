"""Independent check of locality failures: no window improvement at the outermost site.

    python -B six_verify_local.py a b N [write]

With 'write', six_local's search lists every b-minimizer (components up to 10^6 tilings) for
which no pair at the outermost site (3x + 2y) gives an improving window at its nearest level,
in six_out/locality_cex_axbxN.json.  Then, using landscape.moves and six_check.pots only,
for each case: inside the four floors of each level (everything else frozen) the full flip
closure of T, every trit out of it and the full flip closure after those trits are built,
and the script asserts no improvement at the levels tried and an improvement elsewhere.
"""
import json
import sys

import landscape as ls
from six_check import pots


def closure(starts, squares):
    seen, todo = set(starts), list(starts)
    while todo:
        for _, u in ls.moves(todo.pop(), squares, []):
            if u not in seen:
                seen.add(u)
                todo.append(u)
    return seen


def improves(T, g, a, b, N, squares, hexes, pos):
    fl = range(g - 2, g + 2)
    sq = [c for c in squares if all(pos[i][2] in fl for i in c)]
    hx = [c for c in hexes if all(pos[i][2] in fl for i in c)]
    m = pots(T, a, b, N)['b']
    c0 = closure([T], sq)
    assert min(pots(t, a, b, N)['b'] for t in c0) == m, 'T is not a minimizer of its window component'
    after = {u for t in c0 for _, u in ls.moves(t, [], hx)}
    c1 = closure(after, sq)
    best = min(pots(t, a, b, N)['b'] for t in c1)
    return best < m, len(c0), len(after), len(c1), best


def write_cases(a, b, N):
    from six_local import Box, outermost, DIRS, closure as wclosure
    from six_loops import analyse, nearest_levels
    box = Box(a, b, N, 'b')
    out = []
    for l in open(f'six_out/six_{a}x{b}x{N}.jsonl'):
        r = json.loads(l)
        if r['m']['b'][0][0] == 0 or r['size'] > 10 ** 6:
            continue
        X = wclosure([bytes.fromhex(r['m']['b'][1])], box.squares, 10 ** 6)
        m = min(box.pot(t) for t in X)
        for T in sorted(t for t in X if box.pot(t) == m):
            A = analyse(T, box.sh)
            v, cands = outermost(A, box.sh, DIRS[0])
            lv = sorted(set().union(*[nearest_levels(A, *c)[0] for c in cands]))
            res = {g: box.window(T, g, m) for g in lv}
            if not any(w and w[0] for w in res.values()) and all(w is not None for w in res.values()):
                out.append({'T': T.hex(), 'm': m, 'site': [v[0] % a, v[0] // a], 'levels_tried': lv,
                            'comp': r['id']})
    json.dump(out, open(f'six_out/locality_cex_{a}x{b}x{N}.json', 'w'), indent=1)
    print(f'{a}x{b}x{N}: {len(out)} cases written')


def main(a, b, N):
    _, pos, _, squares, hexes = ls.setup(a, b, N)
    cases = json.load(open(f'six_out/locality_cex_{a}x{b}x{N}.json'))
    for c in cases:
        T = bytes.fromhex(c['T'])
        for g in range(2, N, 2):
            ok, n0, nt, n1, best = improves(T, g, a, b, N, squares, hexes, pos)
            want = g not in c['levels_tried']
            print(f"  site {c['site']} level {g}: improves {ok} (expected {want}); window component {n0}, "
                  f"trit targets {nt}, closure after trits {n1}, best after {best}, m {tuple(c['m'])}")
            assert ok == want


if __name__ == '__main__':
    a, b, N = map(int, sys.argv[1:4])
    if 'write' in sys.argv:
        write_cases(a, b, N)
    main(a, b, N)
