# Extremal corners for closest targets.  For every cut-free nonplanar class and every planar G minimizing
# sum |H - G|, take p maximizing H - G and, among those, H (a strict local maximum of H); symmetrically q
# minimizing H - G and then H.  Test whether p can be lowered (when H(p) > G(p)) or q raised (when
# H(q) < G(q)), and whether some corner can be pushed toward G at all.
# usage: python closest.py L M
import sys
from collections import Counter
from classenum import enum_classes, to_tiling
from classlocal import Model
from fastLL import make_checker
from steep_random import mvals, class_has_cut, pushes_at

L, M = int(sys.argv[1]), int(sys.argv[2])
model = Model(L, M); W = L + 1; check = make_checker(L, M)
nc = (L + 1) * (M + 1)
bd = {c for c in range(nc) if c % W in (0, L) or c // W in (0, M)}
planar, cutfree = [], []
def cb(state):
    nf = check(state)[0]
    q = model.clean(to_tiling(L, M, state))
    if nf == 0: planar.append(model.box.height(q)); return
    ss = model.single_strands(q)
    if not class_has_cut(model, q, mvals(model, q), ss): cutfree.append((q, ss))
enum_classes(L, M, cb)
st = Counter()
for q, ss in cutfree:
    h = model.box.height(q)
    low, up = set(), set()
    for c in range(nc):
        if c in bd: continue
        f = pushes_at(model, q, ss, h, c % W, c // W)
        if -1 in f: low.add(c)
        if 1 in f: up.add(c)
    dist = [sum(abs(a - b) for a, b in zip(h, g)) for g in planar]
    best = min(dist)
    res = []
    for g, dv in zip(planar, dist):
        if dv != best: continue
        phi = [a - b for a, b in zip(h, g)]
        ok = False
        if max(phi) > 0:
            top = [c for c in range(nc) if phi[c] == max(phi)]
            hm = max(h[c] for c in top)
            ok |= any(c in low for c in top if h[c] == hm)
        if min(phi) < 0:
            bot = [c for c in range(nc) if phi[c] == min(phi)]
            hm = min(h[c] for c in bot)
            ok |= any(c in up for c in bot if h[c] == hm)
        anyp = any(phi[c] > 0 for c in low) or any(phi[c] < 0 for c in up)
        res.append((ok, anyp))
    st['cut-free classes'] += 1
    st['closest targets: %d' % min(len(res), 5)] += 1
    st['extremal corner works for every closest G'] += all(r[0] for r in res)
    st['extremal corner works for some closest G'] += any(r[0] for r in res)
    st['some push toward every closest G'] += all(r[1] for r in res)
print(L, M, 'planar tilings', len(planar), dict(sorted(st.items())), flush=True)
