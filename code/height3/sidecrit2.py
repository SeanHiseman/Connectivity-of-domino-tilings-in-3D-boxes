# Hand criterion for pushing one side of an edge e = s t of M0 n M2 (m(e) = 2), in the direction that
# lowers m(e), checked against the brute-force local criterion (Proposition 8).
# usage: python sidecrit2.py L M [all]     (default: cut-free classes only)
import sys
from collections import Counter
from classlocal import Model
from classenum import enum_classes, to_tiling
from steep_random import mvals, dual, pushes_at, class_has_cut

def side_good2(model, q, ss, m, s, t, s2, t2):
    """e = s t with m(e) = 2; s2 next to s and t2 next to t on one side."""
    L = model.L
    def partner(v, z):
        c = q[model.idx(*v, z)]; return (c % L, (c // L) % model.M)
    ty = lambda v: model.site_type(q, *v)
    free = lambda v: v in ss
    able = lambda v, T: ty(v) == T or (ty(v) != 'C' and free(v))
    mid_s = ty(s) == 'C' and partner(s, 1) == s2
    mid_t = ty(t) == 'C' and partner(t, 1) == t2
    if mid_s and mid_t: return True, "a'"
    key = (s2, t2) if (s2, t2) in m else (t2, s2)
    if m[key] >= 1: return True, "b':strand"
    if ty(s2) != 'C' and ty(t2) != 'C':
        if ss.get(s2) == t2 or (able(s2, 'U') and able(t2, 'U')) or (able(s2, 'W') and able(t2, 'W')): return True, "b':merge"
    if (mid_t and ty(s2) != 'C') or (mid_s and ty(t2) != 'C'): return True, "c'"
    return False, 'bad'

def main():
    L, M = int(sys.argv[1]), int(sys.argv[2]); allc = len(sys.argv) > 3
    model = Model(L, M); W = L + 1
    kinds = Counter(); mism = [0]; ncls = [0]
    def cb(state):
        if all(x[0] != 'C' for x in state): return
        q = model.clean(to_tiling(L, M, state)); ss = model.single_strands(q); m = mvals(model, q)
        if not allc and class_has_cut(model, q, m, ss): return
        ncls[0] += 1
        h = model.box.height(q)
        for e, v in m.items():
            if v != 2: continue
            (x, y), (a, b) = e
            c1, c2 = dual(e, W)
            hi, lo = (c1, c2) if h[c1] > h[c2] else (c2, c1)
            for corner, sign in ((hi, -1), (lo, 1)):
                i, j = corner % W, corner // W
                if i in (0, L) or j in (0, M): continue
                Q = [(i - 1, j - 1), (i, j - 1), (i, j), (i - 1, j)]
                s, t = (x, y), (a, b)
                others = [u for u in Q if u not in (s, t)]
                s2 = [u for u in others if abs(u[0] - x) + abs(u[1] - y) == 1][0]
                t2 = [u for u in others if u != s2][0]
                ok, kind = side_good2(model, q, ss, m, s, t, s2, t2)
                brute = sign in pushes_at(model, q, ss, h, i, j)
                if ok != brute:
                    mism[0] += 1
                    if mism[0] <= 3: print("MISMATCH", state, e, corner, ok, kind, brute)
                kinds[kind] += 1
    enum_classes(L, M, cb)
    print(L, M, "classes", ncls[0], "mismatches", mism[0], dict(kinds))

if __name__ == "__main__":
    main()
