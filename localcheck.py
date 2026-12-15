# Checks the local push test of localpush.py against Proposition 8 (pushes_at) at every interior corner of
# every height class of L x M, or of a random fraction of the classes.
# usage: python localcheck.py L M [fraction]
import sys, random
from collections import Counter
from classenum import enum_classes, to_tiling
from classlocal import Model
from steep_random import pushes_at
from localpush import pushes
L, M = int(sys.argv[1]), int(sys.argv[2]); frac = float(sys.argv[3]) if len(sys.argv) > 3 else 1.0
random.seed(1)
model = Model(L, M)
st = Counter()
def cb(state):
    if frac < 1 and random.random() > frac: return
    q = model.clean(to_tiling(L, M, state)); ss = model.single_strands(q); h = model.box.height(q)
    for j in range(1, M):
        for i in range(1, L):
            sites = [(i - 1, j - 1), (i, j - 1), (i, j), (i - 1, j)]
            a = pushes([state[x + L * y] for x, y in sites], [s in ss for s in sites], i, j)
            st['corners'] += 1
            if a == frozenset(pushes_at(model, q, ss, h, i, j)): st['agree'] += 1
            else: st['DISAGREE'] += 1
enum_classes(L, M, cb)
print(L, M, dict(st))
