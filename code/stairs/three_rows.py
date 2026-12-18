# Does the Counting Lemma with unions of TWO convex sets fail?  H = the three side rows of layer l without two corners (3l-2 cells).
import sys
from itertools import product
from octant import Matroid, layer
for l in range(6, 13):
    L = layer(l); M = Matroid(l); r = M.rank_full; rows = {u for u in L if min(u) == 0}; H = rows-{(l, 0, 0), (0, l, 0)}; rank = lambda S: len(M.basis(sorted(S)))
    print('l', l, 'rank', r, '|H|', len(H), 'independent', M.indep(sorted(H)), 'nullity of the three rows', len(rows)-rank(rows), end=' ', flush=True)
    if len(H) > r: print('too large to matter'); continue
    conv = {}
    for v in product(range(l+1), repeat=3):
        if sum(v) > l: continue
        for a in product(range(l+1), repeat=3):
            S = frozenset(u for u in L if all(x <= y <= z for x, y, z in zip(v, u, a)))
            if S and S not in conv: conv[S] = len(S)-rank(S)
    conv = {S: n for S, n in conv.items() if n}; one = [S for S, n in conv.items() if len(S-H) < n]; items = sorted(conv, key=lambda S: len(S-H)); two = False; tried = 0
    for i, S in enumerate(items):
        for T in items[:i]:
            # a violated union needs |U - H| < nullity(U); nullity(U) <= |U| - (cells of H in U that are independent)
            U = S | T; tried += 1
            if len(U & H) > rank(U): two = True; break
        if two: break
        if tried > 400000: break
    print('broken by a convex set', bool(one), 'by a union of two', two, 'pairs tried', tried, 'of', len(items)*(len(items)-1)//2, flush=True)
    if l >= 10: break
