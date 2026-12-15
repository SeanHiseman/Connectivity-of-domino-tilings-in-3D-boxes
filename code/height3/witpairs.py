# Witness pairs in every nonplanar height class of L x M x 3.  Steep edges are tested with Propositions 11
# and 11' (fastLL); a class without a steep witness is searched for witness pairs (a lowerable or on the
# boundary, b raisable or on the boundary, H(a) - H(b) > d(b,a)) with the local criterion of Proposition 8.
# usage: python witpairs.py L M
import sys
from collections import Counter
from classenum import enum_classes, to_tiling
from classlocal import Model
from fastLL import make_checker
from steep_random import mvals, class_has_cut, pushes_at
from pushprop import planar_dist

L, M = int(sys.argv[1]), int(sys.argv[2])
model = Model(L, M); D = planar_dist(L, M); W = L + 1; check = make_checker(L, M)
nc = (L + 1) * (M + 1)
bd = {c for c in range(nc) if c % W in (0, L) or c // W in (0, M)}
gd = lambda a, b: abs(a % W - b % W) + abs(a // W - b // W)
st = Counter()
def cb(state):
    st['classes'] += 1
    nf, nw, _, _, n2w = check(state)
    if nf == 0: st['planar'] += 1; return
    if nw or n2w: st['steep witness'] += 1; return
    q = model.clean(to_tiling(L, M, state)); ss = model.single_strands(q); h = model.box.height(q)
    cut = 'with a cut' if class_has_cut(model, q, mvals(model, q), ss) else 'cut-free'
    low, up = set(bd), set(bd)
    for c in range(nc):
        if c in bd: continue
        f = pushes_at(model, q, ss, h, c % W, c // W)
        if -1 in f: low.add(c)
        if 1 in f: up.add(c)
    ds = [gd(a, b) for a in low for b in up if not (a in bd and b in bd) and h[a] - h[b] > D[b][a]]
    st['no steep witness, %s, witness pair at distance %s' % (cut, min(ds) if ds else 'NONE')] += 1
    if not ds: print("NO WITNESS PAIR", cut, state, flush=True)
enum_classes(L, M, cb)
print(L, M, dict(sorted(st.items())), flush=True)
