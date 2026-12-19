"""4x4x4: can the twist-0 single-tiling flip components reach a giant component
while the twist stays in [-W, W]?

Milet's Table 4.1 (arXiv 1503.04617, Example 4.44): at twist 0 the components are
the giant (4,412,646,453 tilings), two of 283,044 and twelve single tilings; at
twist +-1 the giant (310,185,960) and twelve of 236 each; at +-2 two giants of
8,237,514 and two of 718,308.  So a search that stays in [-1,1] and visits more than
2*283,044 + 12 + 24*236 = 571,764 tilings must have entered a giant.
"""
import sys
from collections import deque
import landscape as Ls
from sat_local import main as sat_main

L = M = N = 4
W = int(sys.argv[1]) if len(sys.argv) > 1 else 1
CAP = 600_000
n, pos, idx, squares, hexes = Ls.setup(L, M, N)
iso = sat_main(L, M, N, 0, 100)  # flip-isolated tilings, by twist (one example each)
# get all of them, not one per twist
from pysat.solvers import Cadical153
print('examples by twist:', sorted(iso))
t0 = iso[0]
seen = {t0}
dq = deque([t0])
tw = {t0: 0}
while dq and len(seen) <= CAP:
    t = dq.popleft()
    for kind, u in Ls.moves(t, squares, hexes):
        if u in seen:
            continue
        w = Ls.twist4(u, pos) // 4
        if abs(w) > W:
            continue
        seen.add(u); tw[u] = w; dq.append(u)
from collections import Counter
print(f'window [-{W},{W}]: visited {len(seen)} tilings (cap {CAP}); by twist {dict(sorted(Counter(tw.values()).items()))}')
print('entered a giant component' if len(seen) > 571_764 else 'stayed among small components')
