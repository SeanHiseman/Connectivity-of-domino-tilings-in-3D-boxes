# Two-extremum rule in all-central classes.  For a class T = (T0, T1, T2) and a planar target g != H, put
# psi = H - g and x = h0 + h2.  p+ maximizes psi and then x (taken when max psi > 0); p- minimizes psi and then
# x (taken when min psi < 0).  p+ is a strict local maximum of x, p- a strict local minimum.  The rule works
# for (T, g) if p+ can be lowered or p- raised.  Also tests the tie-break by H instead of x (Section 3).
# Ties: 'any' = some tied corner works, 'all' = every tied corner works.  Also counts the corners that can be
# pushed toward g: the least number over all pairs, and the pairs with exactly one or two (never zero, by
# Theorem 10 and the witness pairs of these classes).
# usage: python central_extremal.py L M [number of random targets g, default all]
import sys
import numpy as np
from collections import Counter
from central import Board

L, M = int(sys.argv[1]), int(sys.argv[2])
B = Board(L, M); nc = B.nc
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
masks = [sum(1 << (s * 4 + (0 if t == s + 1 else 1)) for s, t in enumerate(tp) if t > s) for tp in tilings]
hgt = np.array([B.height(tp) for tp in tilings], dtype=np.int64)
dn = np.zeros((n, nc), bool); upm = np.zeros((n, nc), bool)
for k, (tp, h) in enumerate(zip(tilings, hgt)):
    for p, d in B.flips(tp, list(h)).items():
        (dn if d < 0 else upm)[k, p] = True
bd = B.bd
NEG = -10**9
rng = np.random.default_rng(1)
G = range(n) if len(sys.argv) < 4 else sorted(rng.choice(n, min(n, int(sys.argv[3])), replace=False))

def ext_ok(psi, key, ok, sign):
    """sign=+1: argmax psi then max key, test ok (lowerable); sign=-1: argmin psi then min key."""
    ps, ky = sign * psi, sign * key
    mx = ps.max(1)
    cand = ps == mx[:, None]
    km = np.where(cand, ky, NEG).max(1)
    sel = cand & (ky == km[:, None])
    act = mx > 0
    return act, act & (sel & ok).any(1), act & (~sel | ok).all(1)

st = Counter(); badclasses = {'x any': set(), 'x all': set(), 'H any': set()}
example = None; tight = set()
for i1 in range(n):
    K = [k for k in range(n) if masks[k] & masks[i1] == 0]
    if not K: continue
    K = np.array(K); k = len(K); P = k * k
    H = (hgt[K][:, None, :] + hgt[K][None, :, :] - hgt[i1]).reshape(P, nc)
    X = (hgt[K][:, None, :] + hgt[K][None, :, :]).reshape(P, nc)
    low = (dn[K][:, None, :] | dn[K][None, :, :] | upm[i1] | bd).reshape(P, nc)
    up = (upm[K][:, None, :] | upm[K][None, :, :] | dn[i1] | bd).reshape(P, nc)
    st['classes'] += P
    for g in G:
        psi = H - hgt[g]
        res = {}
        for name, key in (('x', X), ('H', H)):
            ap, pa, pl = ext_ok(psi, key, low, 1)
            am, ma, ml = ext_ok(psi, key, up, -1)
            res[name + ' any'] = pa | ma
            res[name + ' all'] = pl | ml
            if name == 'x':
                st['max side used'] += int(ap.sum()); st['max side alone fails'] += int((ap & ~pa).sum())
                st['min side used'] += int(am.sum()); st['min side alone fails'] += int((am & ~ma).sum())
        st['pairs (class, g)'] += P
        npush = ((psi > 0) & low & ~bd).sum(1) + ((psi < 0) & up & ~bd).sum(1)   # corners pushable toward g
        assert npush.min() >= 1
        st['pairs with exactly one corner pushable toward g'] += int((npush == 1).sum())
        st['pairs with exactly two'] += int((npush == 2).sum())
        st['least number of pushable corners'] = min(st.get('least number of pushable corners', 99), int(npush.min()))
        for c in np.nonzero(npush == 1)[0]: tight.add((i1, int(K[c // k]), int(K[c % k])))
        for name in ('x any', 'x all', 'H any', 'H all'):
            fail = ~res[name]
            st['rule fails: ' + name] += int(fail.sum())
            if name in badclasses:
                for c in np.nonzero(fail)[0]: badclasses[name].add((i1, int(K[c // k]), int(K[c % k])))
            if name == 'x any' and fail.any() and example is None:
                c = int(np.nonzero(fail)[0][0]); example = (int(K[c // k]), i1, int(K[c % k]), g)
for name, s in badclasses.items(): st['classes with a failing g: ' + name] = len(s)
st['classes with such a g'] = len(tight)
print(L, M, 'tilings', n, dict(st), flush=True)
if example: print('example (T0, T1, T2, g) as tiling indices:', example)
