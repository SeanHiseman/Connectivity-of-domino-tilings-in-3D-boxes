# Cyclic flats of the layer matroid M_l (octant.py): unions of circuits that are flats.  They and their ranks determine the matroid.
# Found from closures of random sets and, for small l, of all small circuits; closed under joins (closure of unions).   usage: python flats.py l seconds seed
import sys, random, time
from itertools import permutations
from collections import Counter
from octant import Matroid, layer, draw
def closure(M, S):
    I = M.basis(sorted(S)); return frozenset(x for x in layer(M.l) if x in S or M.circuit(I, x) is not None), len(I)
def cyclic_part(M, F):
    """union of the circuits inside F"""
    I = M.basis(sorted(F)); out = set()
    for x in F:
        if x not in I: out |= M.circuit(I, x)
    return frozenset(out)
if __name__ == '__main__':
    l, sec, seed = int(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3]); M = Matroid(l); L = layer(l); rnd = random.Random(seed); t0 = time.time(); flats = {}; hits = Counter()
    def add(S):
        F, r = closure(M, S); F = cyclic_part(M, F)
        if F:
            F, r = closure(M, F); hits[F] += 1; flats.setdefault(F, r)
    while time.time()-t0 < sec:
        # random sets concentrated near a random wall or corner
        w = [rnd.choice((0, 0, .5, 1, 2, 4)) for _ in range(3)]; key = {u: sum(a*b for a, b in zip(w, u))+rnd.random()*rnd.choice((.01, 1, 3)) for u in L}
        S = sorted(L, key=key.get)[:rnd.randrange(2, M.rank_full+3)]; add(S)
    orb = {}
    for F, r in flats.items(): orb.setdefault(min(tuple(sorted(tuple(u[p[n]] for n in range(3)) for u in F)) for p in permutations(range(3))), []).append(r)
    print('layer', l, 'points', len(L), 'rank', M.rank_full, 'cyclic flats found', len(flats), 'up to symmetry', len(orb), 'least hits', min(hits.values()))
    items = sorted(orb.items(), key=lambda t: (t[1][0], len(t[0])))
    for i in range(0, len(items), 7):
        part = items[i:i+7]; print('   '.join(f'r={r[0]} n={len(o)} x{len(r)}'.ljust(2*l+1) for o, r in part))
        pics = [draw(set(o), l) for o, r in part]
        for q in range(l+1): print('   '.join(p[q].ljust(max(2*l+1, len(f'r={r[0]} n={len(o)} x{len(r)}'))) for p, (o, r) in zip(pics, part)))
        print()
