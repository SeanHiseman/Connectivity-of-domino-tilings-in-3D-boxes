# Random test of the steep-edge lemma with tilings weighted by lam^(number of central sites),
# to reach dense, cut-free classes.  usage: python weighted_random.py L M samples seed lam
import sys, random
from collections import Counter
from detour import apply
from random_test import straight
from classlocal import Model
from fastLL import make_checker
from steep_random import mvals, class_has_cut

def to_state(model, q):
    L, M = model.L, model.M
    st = []
    for y in range(M):
        for x in range(L):
            ds = []
            for z in range(3):
                c = q[model.idx(x, y, z)]
                a, b, cz = c % L, (c // L) % M, c // (L * M)
                if cz != z: ds.append(None)
                else: ds.append({(1, 0): 0, (0, 1): 1, (-1, 0): 2, (0, -1): 3}[(a - x, b - y)])
            if ds[1] is not None: st.append(('C', ds[0], ds[1], ds[2]))
            elif ds[0] is not None: st.append(('U', ds[0]))
            else: st.append(('W', ds[2]))
    return st

def main():
    L, M, samples, seed = map(int, sys.argv[1:5]); lam = float(sys.argv[5])
    random.seed(seed)
    model = Model(L, M); box = model.box
    check = make_checker(L, M)
    p = straight(box)
    LM = L * M
    def central(p, k):   # site k central iff its middle cell is horizontal
        c = k + LM
        return p[c] // LM == 1
    stats = Counter(); ex = []
    for s in range(samples):
        for _ in range(200 * box.N):
            cy = random.choice(model.allcyc)
            u = apply(p, cy, random.randint(0, 1))
            if u is None: continue
            sites = {c % LM for c in cy}
            d = sum(central(u, k) - central(p, k) for k in sites)
            if d >= 0 or random.random() < lam ** d:
                p = list(u)
        q = model.clean(p)
        st = to_state(model, q)
        nf, nw, nb, _, _ = check(st)
        stats['samples'] += 1
        if nf:
            stats['max(bad - dominoes)'] = max(stats.get('max(bad - dominoes)', -10**9), nb - nf)
            if nb >= nf: stats['bad >= dominoes'] += 1
        stats['central sites'] += sum(x[0] == 'C' for x in st)
        if nf == 0: stats['planar'] += 1; continue
        ss = model.single_strands(q); m = mvals(model, q)
        cut = class_has_cut(model, q, m, ss)
        if cut: stats['has cut'] += 1
        else:
            stats['cut-free'] += 1
            if nw: stats['cut-free with witness'] += 1
            else:
                stats['CUT-FREE, NO WITNESS'] += 1
                if len(ex) < 3: ex.append(st)
        if not nw: stats['no witness (any)'] += 1
    stats['central sites'] = round(stats['central sites'] / max(1, stats['samples']) / LM, 3)
    print(L, M, 'lam', lam, dict(stats), flush=True)
    for e in ex: print("EX", e)

if __name__ == "__main__":
    main()
