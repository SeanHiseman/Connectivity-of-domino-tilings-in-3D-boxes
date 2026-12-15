# Distribution of (bad sides - middle-floor dominoes) over all height classes of L x M x 3,
# and the number of classes with a middle-floor domino bad on both sides.  usage: python badcount.py L M
import sys
from collections import Counter
from classenum import enum_classes
from fastLL import make_checker

L, M = int(sys.argv[1]), int(sys.argv[2])
check = make_checker(L, M)
diff, two = Counter(), Counter()
def cb(state):
    nf, nw, nb, ntwo, _ = check(state)
    if nf == 0: return
    diff[nb - nf] += 1
    if ntwo: two['classes with a domino bad on both sides'] += 1
enum_classes(L, M, cb)
print(L, M, 'bad sides - dominoes:', dict(sorted(diff.items())), dict(two))
