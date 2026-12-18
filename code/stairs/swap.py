# Attack on the Exchange Claim (X).  Layer 5, F = {u_1 <= 1, u_2 <= 4} (10 cells, rank 8, rank of the layer 9).  c1 = (2,4,0) and c2 = (1,5,0) reach F only in y = (1,4,0).
# C = c1, c2, one cell c with all its up-neighbors in F, and 9 cells whose up-neighbors are all in {u_1 >= 2}.  Then F must be used exactly by c and by one of c1, c2.
from itertools import combinations
from collections import Counter
from path_case import *
W = Layer(6); F = {u for u in W.L if u[0] <= 1 and u[1] <= 4}; print('cells of F', len(F), 'rank', W.m.rank(F), 'of', W.m.full, 'closed', W.m.parts(F)[2] == F)
c1, c2 = (2, 4, 0), (1, 5, 0); inner = [c for c in W.T if c not in (c1, c2) and set(up(c)) <= F]; outer = [c for c in W.T if set(up(c)) <= {u for u in W.L if u[0] >= 2}]
print('cells inside', len(inner), 'cells outside', len(outer)); st = Counter(); bad = []
for c in inner:
    for O in combinations(outer, 9):
        C = tuple(sorted((c1, c2, c)+O)); assert len(C) == W.need; good = W.states(C)
        if not good: st['no state'] += 1; continue
        left = set(good); comps = []
        while left:
            todo = [left.pop()]; n = 1
            for x in todo:
                for z in W.steps(C, x, good):
                    if z in left: left.remove(z); todo.append(z); n += 1
            comps.append(n)
        i, j = C.index(c1), C.index(c2); st[len(comps), 'components', len({(M[i], M[j]) for M in good}), 'positions of (c1,c2)'] += 1
        if len(comps) > 1: bad.append((len(good), C, comps))
print(dict(st)); bad.sort()
if bad: print('SMALLEST DISCONNECTED', bad[0]); print('\n'.join(draw(set(bad[0][1]), 6)))
