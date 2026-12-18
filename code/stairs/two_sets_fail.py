# The condition "unions of two convex sets" is not enough at l = 9.  H = the three side rows of layer 9 without two corners.
# If H is a circuit with |H| = rank and the three rows are a flat, then every S with |H & S| > r(S) satisfies H <= S <= three rows,
# and no union of two convex sets inside the three rows covers H (checked below over all convex sets).
from itertools import product
from recursion import M
l = 9; m = M(l); rows = {u for u in m.L if min(u) == 0}; H = rows-{(l, 0, 0), (0, l, 0)}
r, C, cl = m.parts(H); print('rank of M_9', m.full, ' |H|', len(H), ' r(H)', r, ' coloops of H', len(C), ' nullity', len(H)-r, ' closure of H is the three rows', cl == rows, ' rows have rank', m.rank(rows), 'and', len(rows), 'cells')
assert r == len(H)-1 and not C and cl == rows      # nullity 1 and no coloops: H is a circuit
conv = set()
for v in product(range(l+1), repeat=3):
    if sum(v) > l: continue
    for a in product(*(range(x, l+1) for x in v)):
        if sum(a) < l: continue
        S = frozenset(u for u in m.L if all(p <= q <= s for p, q, s in zip(v, u, a)))
        if S and S <= rows: conv.add(S)
print('convex sets inside the three rows', len(conv), ' two of them cover H:', any(H <= S | T for S in conv for T in conv))
