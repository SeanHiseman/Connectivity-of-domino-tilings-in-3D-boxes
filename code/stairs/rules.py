# Peel a whole layer C (a random basis of the layer matroid, no holes at the start) by a rule; an adversary chooses the partners by random weights, so that
# structured sets of holes appear.  Counts how often the cell chosen by the rule is not joined ("fail"), and how often no cell at all works ("dead").
# usage: python rules.py t seconds seed
import sys, random, time
from collections import Counter
sys.argv, args = [sys.argv[0], sys.argv[1], '0', sys.argv[3], '1'], sys.argv
from bad_states import *
sec = float(args[2]); RULES = {
 'corner first': lambda c, C: -max(c),
 'corner first, wall last': lambda c, C: (min(c) == 0, -max(c)),
 'middle first': lambda c, C: max(c),
 'fixed order': lambda c, C: c,
 'wall first': lambda c, C: (min(c), -max(c)),
}
def weights(cells):
    w = [rnd.choice((0, 0, 1, 2, 3, -1, -2)) for _ in range(3)]; nz = rnd.choice((.01, .5, 2, 6)); return {u: sum(x*y for x, y in zip(w, u))+rnd.random()*nz for u in cells}
def basis(l):
    """random basis of the layer-l matroid, structured by random weights"""
    W = {u for q in range(l-1, -1, -2) for u in layer(q)}; mate = {}; inv = {}; out = set()
    def aug(x0):
        prev = {}; todo = [x0]
        for x in todo:
            for q in up(x)+(down(x) if sum(x) < l else []):
                if q in W and q not in prev:
                    prev[q] = x
                    if q not in mate:
                        while q: x = prev[q]; nxt = inv.get(x); mate[q] = x; inv[x] = q; q = nxt
                        return True
                    todo.append(mate[q])
        return False
    for q in range(l-2, -1, -2):
        for x in layer(q): aug(x)
    key = weights(layer(l))
    for x in sorted(layer(l), key=key.get):
        if aug(x): out.add(x)
    return out
for name, rule in RULES.items():
    st = Counter(); t0 = time.time(); bad = Counter()
    while time.time()-t0 < sec/len(RULES):
        C = basis(t); H = set(L); M = solve(BK | H, WU | C); key = weights(L); st['layers'] += 1
        while C:
            c = min(C, key=lambda x: (rule(x, C), x)); dirs, links, ok = analyse(C, H, M, c); st['steps'] += 1
            if not ok:
                st['fail'] += 1; bad[tuple(sorted(c)), len(C)] += 1
                if not any(analyse(C, H, M, x)[2] for x in C): st['dead'] += 1
                break
            q = max(dirs, key=lambda m: key[tuple(v-(n == m) for n, v in enumerate(c))]) if rnd.random() < .9 else rnd.choice(dirs); C = C-{c}; H = H-{tuple(v-(n == q) for n, v in enumerate(c))}; M = solve(BK | H, WU | C, M)
    print('t', t, 'rule', name, dict(st), 'failures at (cell, cells left):', dict(bad.most_common(5)), flush=True)
