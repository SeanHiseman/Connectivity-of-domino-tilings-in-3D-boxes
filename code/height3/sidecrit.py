# Hand criterion for pushing one side of a middle-floor domino f = s s' (m(f) = -1), checked against
# the brute-force local criterion on every class; also tallies the patterns of bad sides.
# usage: python sidecrit.py L M
import sys
from collections import Counter
from classlocal import Model
from classenum import enum_classes, to_tiling
from steep_random import mvals, dual, pushes_at, class_has_cut

def side_good(model, q, ss, s, s2, t, t2):
    """s, s2 central with s s2 in M1; t next to s, t2 next to s2 on one side (inside the box)."""
    L = model.L
    def partner(v, z):
        c = q[model.idx(*v, z)]; return (c % L, (c // L) % model.M)
    ty = lambda v: model.site_type(q, *v)
    free = lambda v: v in ss
    def able(v, T):   # v can have type T in some member
        return ty(v) == T or (ty(v) != 'C' and free(v))
    # (a)
    if ty(t) == 'C' and ty(t2) == 'C' and partner(t, 1) == t2: return True, 'a:M1'
    if ty(t) != 'C' and ty(t2) != 'C':
        if ss.get(t) == t2: return True, 'a:same strand'
        if (able(t, 'U') and able(t2, 'U')) or (able(t, 'W') and able(t2, 'W')): return True, 'a:fuse'
    A, B = partner(s, 0) == t, partner(s, 2) == t
    A2, B2 = partner(s2, 0) == t2, partner(s2, 2) == t2
    if (A and A2) or (B and B2): return True, 'b'
    if (A and able(t2, 'W')) or (A2 and able(t, 'W')) or (B and able(t2, 'U')) or (B2 and able(t, 'U')):
        return True, 'c'
    # bad: describe the pattern
    def desc(v):
        T = ty(v)
        return T if T == 'C' else T + ('*' if free(v) else '')
    into = ''.join(k for k, f in (('0', A), ('2', B)) if f) + '|' + ''.join(k for k, f in (('0', A2), ('2', B2)) if f)
    pair = tuple(sorted((desc(t), desc(t2))))
    return False, 'into=%s sites=%s' % (into, pair)

def main():
    L, M = int(sys.argv[1]), int(sys.argv[2])
    model = Model(L, M)
    W = L + 1
    good_kind, bad_kind = Counter(), Counter()
    mism = [0]; ncls = [0]
    def cb(state):
        if all(st[0] != 'C' for st in state): return
        p = to_tiling(L, M, state)
        q = model.clean(p)
        ss = model.single_strands(q)
        m = mvals(model, q)
        if class_has_cut(model, q, m, ss): return
        ncls[0] += 1
        h = model.box.height(q)
        for e, v in m.items():
            if v != -1: continue
            (x, y), (a, b) = e
            c1, c2 = dual(e, W)
            hi, lo = (c1, c2) if h[c1] > h[c2] else (c2, c1)
            for corner, sign in ((hi, -1), (lo, 1)):
                i, j = corner % W, corner // W
                if i in (0, L) or j in (0, M): continue
                # side sites: the square Q_corner minus {s, s'}
                Q = [(i - 1, j - 1), (i, j - 1), (i, j), (i - 1, j)]
                s, s2 = (x, y), (a, b)
                others = [v for v in Q if v not in (s, s2)]
                t = [v for v in others if abs(v[0] - x) + abs(v[1] - y) == 1][0]
                t2 = [v for v in others if v != t][0]
                ok, kind = side_good(model, q, ss, s, s2, t, t2)
                brute = sign in pushes_at(model, q, ss, h, i, j)
                if ok != brute:
                    mism[0] += 1
                    if mism[0] <= 3: print("MISMATCH", state, e, corner, ok, kind, brute)
                (good_kind if ok else bad_kind)[kind] += 1
    enum_classes(L, M, cb)
    print(L, M, "cut-free classes", ncls[0], "mismatches", mism[0])
    print("good sides:", dict(good_kind))
    print("bad sides:")
    for k, v in bad_kind.most_common(): print("  ", v, k)

if __name__ == "__main__":
    main()
