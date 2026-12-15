# For every class with no middle-floor witness, decide whether it has a cut (and which kind).
import sys
from collections import Counter
from classenum import enum_classes, to_tiling
from classlocal import Model
from fastLL import make_checker
from steep_random import mvals, perfect_matching

L, M = int(sys.argv[1]), int(sys.argv[2])
check = make_checker(L, M); model = Model(L, M)
st = Counter()
def cut_kinds(q, m, ss):
    k = []
    for c in range(1, L):
        if all(m[((c - 1, y), (c, y))] == 0 for y in range(M)): k.append('x=%d' % c)
    for c in range(1, M):
        if all(m[((x, c - 1), (x, c))] == 0 for x in range(L)): k.append('y=%d' % c)
    for t, name in (('W', 'z=1'), ('U', 'z=2')):
        nodes = set(ss.keys()) | {(x, y) for x in range(L) for y in range(M) if model.site_type(q, x, y) == t and (x, y) not in ss}
        if perfect_matching(nodes, L): k.append(name)
    return tuple(k)
def cb(state):
    st['classes'] += 1
    nf, nw, nb, _, _ = check(state)
    if nf == 0: st['planar'] += 1
    if nf == 0 or nw: return
    q = model.clean(to_tiling(L, M, state)); ss = model.single_strands(q); m = mvals(model, q)
    st[cut_kinds(q, m, ss)] += 1
enum_classes(L, M, cb)
print(L, M, dict(st))
