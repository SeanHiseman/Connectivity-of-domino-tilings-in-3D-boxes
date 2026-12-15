# Steep-edge conjecture on every height class of L x M x 3.  Middle-floor dominoes are tested with
# Proposition 11 (fastLL); in a class where none is a witness every steep edge is tested with the local
# criterion of Proposition 8, compared with Proposition 11', and the class is tested for cuts
# (Lemma 3, Proposition 9).  Cut-free classes without any witness are printed.
# usage: python nowit_full.py L M
import sys
from collections import Counter
from classenum import enum_classes, to_tiling
from classlocal import Model
from fastLL import make_checker
from steep_random import mvals, class_has_cut
from steep_rules import records

L, M = int(sys.argv[1]), int(sys.argv[2])
check = make_checker(L, M); model = Model(L, M)
st = Counter()
def cb(state):
    st['classes'] += 1
    nf, nw, nb, _, n2w = check(state)
    if nf == 0: st['planar'] += 1; return
    if nw: return
    st['no middle-floor witness'] += 1
    p = to_tiling(L, M, state); q = model.clean(p)
    rec = records(model, p)[0]
    wit = [r for r in rec if r['hig'] and r['log']]
    if (n2w > 0) != bool(wit): st['PROPOSITION 11 DISAGREES WITH PROPOSITION 8'] += 1
    if class_has_cut(model, q, mvals(model, q), model.single_strands(q)):
        st['  of these, with a cut'] += 1; return
    st['  of these, cut-free'] += 1
    if wit: st['    cut-free with a witness at an edge with m=2' if all(r['m'] == 2 for r in wit) else '    cut-free with another witness'] += 1
    else:
        st['    CUT-FREE WITHOUT ANY WITNESS'] += 1
        print("COUNTEREXAMPLE", state, flush=True)
enum_classes(L, M, cb)
print(L, M, dict(st))
