# Adversarial search for counterexamples to the steep-edge conjecture: anneal over tilings of
# L x M x 3 to minimise the number of middle-floor witnesses (wit), of all witness steep edges (steep),
# or to maximise bad sides - dominoes (bad).  In mode steep, cut-free classes without a witness steep edge
# are searched for witness pairs, and the distance of the closest pair is recorded.
# usage: python anneal.py L M steps seed beta mode      mode = wit | steep | bad
import sys, random, math
from collections import Counter
from detour import apply
from random_test import straight
from classlocal import Model
from fastLL import make_checker
from weighted_random import to_state
from steep_random import mvals, class_has_cut, pushes_at
from pushprop import planar_dist

def main():
    L, M, steps, seed = map(int, sys.argv[1:5]); beta = float(sys.argv[5]); mode = sys.argv[6]
    random.seed(seed)
    model = Model(L, M); check = make_checker(L, M)
    p = straight(model.box)
    W = L + 1; nc = W * (M + 1)
    bd = {c for c in range(nc) if c % W in (0, L) or c // W in (0, M)}
    D = planar_dist(L, M) if mode == 'steep' else None
    def pair_dist(q):
        ss = model.single_strands(q); h = model.box.height(q)
        low, up = set(bd), set(bd)
        for c in range(nc):
            if c in bd: continue
            f = pushes_at(model, q, ss, h, c % W, c // W)
            if -1 in f: low.add(c)
            if 1 in f: up.add(c)
        ds = [abs(a % W - b % W) + abs(a // W - b // W) for a in low for b in up
              if not (a in bd and b in bd) and h[a] - h[b] > D[b][a]]
        return min(ds) if ds else 'NONE'
    def score(p):
        q = model.clean(p); st = to_state(model, q)
        nf, nw, nb, ntwo, n2w = check(st)
        if mode == 'steep': nw += n2w
        if nf == 0: return 10**6, q, nf, nw, nb
        s = nw if mode in ('wit', 'steep') else -(nb - nf)
        return s, q, nf, nw, nb
    cur, q, nf, nw, nb = score(p)
    stats = Counter(); best = (cur, None)
    seen = set()
    for it in range(steps):
        u = apply(p, random.choice(model.allcyc), random.randint(0, 1))
        if u is None: continue
        s, q2, nf2, nw2, nb2 = score(u)
        if s <= cur or random.random() < math.exp(-beta * (s - cur)):
            p, cur, q, nf, nw, nb = list(u), s, q2, nf2, nw2, nb2
            stats['accepted'] += 1
            stats['max(bad - dominoes)'] = max(stats.get('max(bad - dominoes)', -10**9), nb - nf)
            if nf and nw == 0:
                key = tuple(q)
                if key not in seen:
                    seen.add(key)
                    ss = model.single_strands(q); m = mvals(model, q)
                    stats['no-witness tilings (distinct)'] += 1
                    if not class_has_cut(model, q, m, ss):
                        stats['CUT-FREE WITHOUT WITNESS'] += 1
                        if mode == 'steep':
                            k = pair_dist(q); stats['  closest witness pair at distance %s' % k] += 1
                        print("COUNTEREXAMPLE", to_state(model, q), flush=True)
            if nf and nb >= nf and not class_has_cut(model, q, mvals(model, q), model.single_strands(q)):
                stats['cut-free with bad >= dominoes'] += 1
    print(L, M, 'beta', beta, mode, dict(stats), flush=True)

if __name__ == "__main__":
    main()
