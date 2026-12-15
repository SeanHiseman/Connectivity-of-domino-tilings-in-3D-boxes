# Extremal witness pairs.  For corners a, b let E(a,b) = H(a) - H(b) - d(b,a), where d(b,a) is the largest
# planar difference G(a) - G(b).  A witness pair has E > 0, a lowerable or on the boundary, b raisable or on
# the boundary.  For every cut-free nonplanar class, test whether some / every pair of maximal E is a witness,
# and record the shortest witness pair.
# usage: python maxex.py L M            (all classes)
#        python maxex.py L M file       (classes from the COUNTEREXAMPLE lines of file)
import sys, ast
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
def test(state, need_cut_test=True):
    p = to_tiling(L, M, state); q = model.clean(p); ss = model.single_strands(q)
    if need_cut_test and class_has_cut(model, q, mvals(model, q), ss): return
    st['cut-free nonplanar'] += 1
    h = model.box.height(q)
    low, up = set(bd), set(bd)
    for c in range(nc):
        if c in bd: continue
        f = pushes_at(model, q, ss, h, c % W, c // W)
        if -1 in f: low.add(c)
        if 1 in f: up.add(c)
    E = {(a, b): h[a] - h[b] - D[b][a] for a in range(nc) for b in range(nc) if a != b and not (a in bd and b in bd)}
    emax = max(E.values())
    top = [pr for pr, v in E.items() if v == emax]
    wit = lambda pr: pr[0] in low and pr[1] in up
    st['max E = %d' % emax] += 1
    st['some max-E pair is a witness'] += any(map(wit, top))
    st['every max-E pair is a witness'] += all(map(wit, top))
    ws = [gd(*pr) for pr, v in E.items() if v > 0 and wit(pr)]
    st['shortest witness pair at distance %s' % (min(ws) if ws else 'NONE')] += 1
    if not any(map(wit, top)) and st['printed'] < 3:
        st['printed'] += 1
        print("max-E pairs not witnesses:", [((a % W, a // W), (b % W, b // W)) for a, b in top][:6], state, flush=True)
def cb(state):
    if check(state)[0] == 0: return
    test(state)
if len(sys.argv) > 3:
    for line in open(sys.argv[3]):
        if line.startswith("COUNTEREXAMPLE"): test(ast.literal_eval(line[len("COUNTEREXAMPLE "):]), False)
else:
    enum_classes(L, M, cb)
st.pop('printed', None)
print(L, M, dict(sorted(st.items())))
