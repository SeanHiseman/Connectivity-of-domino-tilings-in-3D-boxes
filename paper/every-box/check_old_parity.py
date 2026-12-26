"""Is Lemma 2 of the first version of notes/EVERYBOX.md (commit 3ae0de9) true as it was worded?  No.  'A line crosses G at a vertex v of G if its two ends at v lie on
different sides of G.  It is impossible that exactly one line crosses G and that it does so exactly once.'
An end that belongs to G lies on no side.  The sum of Lemma 3.2 of the paper is computed for the same curves.  usage: a b slabs seed"""
import sys
from collections import Counter
from check_parity_lib import curves_of, inside, mid, path
from slab import *

a, b, T, rnd = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), random.Random(int(sys.argv[4])); N = Counter(); best = None
while N['slabs'] < T:
    F = random_slab(a, b, rnd.choice([0, .1, .2]), rnd)
    if F is None: continue
    N['slabs'] += 1; A, H = arcs(F, a, b); P = pairing(F, a, b, rnd); E = ends(F, a, b)
    where = {}                                   # (v, site) -> point on the arc or half arc that has this end
    for u, s, w in A: where[u, s] = where[w, s] = (mid(path(u, s, w)), (u, s, w))
    for v, s, k in H: where[v, s] = (((v[0]+s[0]+.5)/2, (v[1]+s[1]+.5)/2), None)
    # which line does a pair belong to: join pairs along arcs
    lab = {}
    def root(x):
        while lab.setdefault(x, x) != x: x = lab[x]
        return x
    for (v, s), t in P.items(): lab[root(('i', v, s))] = root(('o', v, t))
    for u, s, w in A: lab[root(('o', u, s))] = root(('i', w, s))
    for G, closed in curves_of(A, a, b, rnd):
        used = set(G); poly = [p for arc in G for p in path(*arc)[:3]] + ([] if closed else [G[-1][2]])
        on = {x for u, s, w in G for x in (u, w)}; cross = []; tot = 0
        for v in on:
            for s, k in E[v].items():
                pt, arc = where[v, s]
                if arc not in used and inside(pt, poly): tot += 1
        for (v, s), t in P.items():
            if v in on and where[v, s][1] not in used and where[v, t][1] not in used:
                if inside(where[v, s][0], poly) != inside(where[v, t][0], poly): cross.append((root(('i', v, s)), v))
        N['curves'] += 1; assert tot % 2 == 0
        if len(cross) == 1:
            N['crossed exactly once'] += 1
            if best is None or len(G) < len(best[1]): best = (F, G, closed, cross[0][1], P)
print(a, b, dict(N))
if best:
    F, G, closed, v, P = best
    for y in reversed(range(b)):
        g = lambda z, s: F[z][s] if isinstance(F[z][s], str) else {(1,0):'>',(-1,0):'<',(0,1):'^',(0,-1):'v'}[(F[z][s][0]-s[0], F[z][s][1]-s[1])]
        print('   ', ''.join(g(0, (x, y)) for x in range(a)), ' ', ''.join(g(1, (x, y)) for x in range(a)))
    print('  curve', G, 'closed by arcs' if closed else 'closed by a grid edge', '| crossed once, at', v)
    print('  pairing on the curve', {k: t for k, t in P.items() if k[0] in {x for u, s, w in G for x in (u, w)}})
