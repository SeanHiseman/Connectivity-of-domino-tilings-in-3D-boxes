"""Z1 in a two-floor box: do all twist-0 flip components lie in one component of the
flip+trit graph restricted to |twist| <= 1?  Usage: python z1_two.py a b"""
import sys

from landscape import setup, tilings, twist4, moves, find
from collections import Counter
a, b = map(int, sys.argv[1:])
n, pos, idx, squares, hexes = setup(a, b, 2)
T = tilings(a, b, 2); ix = {t: i for i, t in enumerate(T)}
tw = [twist4(t, pos) // 4 for t in T]
pf = list(range(len(T))); pz = list(range(len(T)))
for i, t in enumerate(T):
    if abs(tw[i]) > 1: continue
    for k, u in moves(t, squares, hexes):
        j = ix[u]
        if abs(tw[j]) > 1: continue
        if k == 'f':
            ri, rj = find(pf, i), find(pf, j)
            if ri != rj: pf[ri] = rj
        ri, rj = find(pz, i), find(pz, j)
        if ri != rj: pz[ri] = rj
zero = [i for i in range(len(T)) if tw[i] == 0]
fc = Counter(find(pf, i) for i in zero)
big = {find(pz, i) for i in zero}
print(f'{a}x{b}x2: twist-0 flip components {sorted(fc.values(), reverse=True)}; '
      f'they lie in {len(big)} component(s) of the |twist|<=1 graph; '
      f'twist range {min(tw)}..{max(tw)}')
