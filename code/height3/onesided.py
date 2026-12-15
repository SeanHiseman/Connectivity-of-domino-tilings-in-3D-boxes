# One-sided push property.  (H1): for every planar G with H > G somewhere, some corner with H > G can be
# lowered.  (H1'): the same with H < G and raising.  H1 fails iff the least planar G with G >= H at every
# corner that can be lowered or lies on the boundary, G(x) = max_a (H(a) - d(x,a)), agrees with H on the
# boundary but lies below H somewhere.
# usage: python onesided.py L M [cutfree]
import sys
from collections import Counter
from classenum import enum_classes, to_tiling
from classlocal import Model
from fastLL import make_checker
from steep_random import mvals, class_has_cut, pushes_at
from pushprop import planar_dist

L, M = int(sys.argv[1]), int(sys.argv[2]); only_cutfree = len(sys.argv) > 3
model = Model(L, M); D = planar_dist(L, M); W = L + 1; check = make_checker(L, M)
nc = (L + 1) * (M + 1)
bd = [c for c in range(nc) if c % W in (0, L) or c // W in (0, M)]
inner = [c for c in range(nc) if c not in set(bd)]
st = Counter()

def one_sided(h, A, sign):
    # sign = +1: G = least planar function >= H on A; holds iff G is infeasible on the boundary or G >= H
    # sign = -1: G = greatest planar function <= H on A; holds iff infeasible or G <= H
    if sign > 0:
        G = [max(h[a] - D[x][a] for a in A) for x in range(nc)]
        if any(G[c] != h[c] for c in bd): return True
        return all(G[x] >= h[x] for x in range(nc))
    G = [min(h[a] + D[a][x] for a in A) for x in range(nc)]
    if any(G[c] != h[c] for c in bd): return True
    return all(G[x] <= h[x] for x in range(nc))

def cb(state):
    if check(state)[0] == 0: return
    q = model.clean(to_tiling(L, M, state)); ss = model.single_strands(q)
    cut = class_has_cut(model, q, mvals(model, q), ss)
    if only_cutfree and cut: return
    h = model.box.height(q)
    low, up = list(bd), list(bd)
    for c in inner:
        f = pushes_at(model, q, ss, h, c % W, c // W)
        if -1 in f: low.append(c)
        if 1 in f: up.append(c)
    tag = 'with a cut' if cut else 'cut-free'
    st[tag] += 1
    h1 = one_sided(h, low, 1); h1p = one_sided(h, up, -1)
    st[tag + ': H1 holds'] += h1; st[tag + ": H1' holds"] += h1p; st[tag + ': both'] += h1 and h1p
    if not (h1 or h1p): print("PUSH PROPERTY FAILS", state, flush=True)
enum_classes(L, M, cb)
print(L, M, dict(sorted(st.items())), flush=True)
