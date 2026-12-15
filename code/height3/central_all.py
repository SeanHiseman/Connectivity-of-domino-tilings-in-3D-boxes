# Witness pairs in every all-central class of an L x M board: all triples (T0, T1, T2) of tilings with T1
# sharing no domino with T0 or T2.  For each T1 the pairs (T0, T2) are handled at once with numpy.
# usage: python central_all.py L M
import sys
import numpy as np
from collections import Counter
from central import Board

L, M = int(sys.argv[1]), int(sys.argv[2])
B = Board(L, M); nc = B.nc; W = B.W
site = lambda x, y: x + L * y
tilings = []
part = [-1] * (L * M)
def rec(s):
    while s < L * M and part[s] >= 0: s += 1
    if s == L * M: tilings.append(list(part)); return
    x, y = s % L, s // L
    for t in ([site(x + 1, y)] if x + 1 < L else []) + ([site(x, y + 1)] if y + 1 < M else []):
        if part[t] < 0:
            part[s], part[t] = t, s; rec(s + 1); part[s] = part[t] = -1
rec(0)
n = len(tilings)
mask = np.array([sum(1 << (s * 4 + (0 if t == s + 1 else 1)) for s, t in enumerate(tp) if t > s) for tp in tilings], dtype=object)
hgt = np.array([B.height(tp) for tp in tilings], dtype=np.int64)
fl = [B.flips(tp, list(h)) for tp, h in zip(tilings, hgt)]
dn = np.zeros((n, nc), bool); upm = np.zeros((n, nc), bool)       # flip lowers / raises the floor height
for k, f in enumerate(fl):
    for p, d in f.items():
        if d < 0: dn[k, p] = True
        else: upm[k, p] = True
D = B.D; bd = B.bd
negD = -D                                                          # negD[b, a] = -d(b, a)
st = Counter()
masks = [int(m) for m in mask]
for i1 in range(n):
    K = [k for k in range(n) if masks[k] & masks[i1] == 0]
    if not K: continue
    K = np.array(K); k = len(K)
    H = hgt[K][:, None, :] + hgt[K][None, :, :] - hgt[i1]          # k x k x nc
    low = dn[K][:, None, :] | dn[K][None, :, :] | upm[i1] | bd     # lowering H: outer floor down, T1 up
    up = upm[K][:, None, :] | upm[K][None, :, :] | dn[i1] | bd
    H = H.reshape(k * k, nc); low = low.reshape(k * k, nc); up = up.reshape(k * k, nc)
    Hl = np.where(low, H, -10**6)                                  # candidates a
    has = np.zeros(k * k, bool)
    for c0 in range(0, k * k, 256):
        c1 = min(k * k, c0 + 256)
        best = (Hl[c0:c1, None, :] + negD[None, :, :]).max(axis=2)  # best[., b] = max_a H(a) - d(b, a)
        has[c0:c1] = ((best > H[c0:c1]) & up[c0:c1]).any(axis=1)
    st['all-central classes'] += k * k
    st['with a witness pair'] += int(has.sum())
    if not has.all():
        bad = np.nonzero(~has)[0][:2]
        for b in bad: print("NO WITNESS PAIR", i1, K[b // k], K[b % k], flush=True)
print(L, M, 'tilings', n, dict(st), flush=True)
