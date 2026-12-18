# Layer Claim: region = layers 0..t-1 (far-corner coordinates) plus a set C of cells of layer t.  States: matchings M of C into layer t-1 whose
# complement H can be tiled together with the layers above.  Single moves: one cell of C changes its partner by a flip or a trit that exists in some
# tiling (depends only on H + partner, the cell and the two directions), or three cells of C turn around a hexagon.   Claim: the graph of states is connected.
# usage: [FAR=a,b,c] python layer_claim.py t all|seconds [seed]        FAR = far corner distances of the cell 000 of the box
import os, sys, random, time
from itertools import combinations
from collections import Counter
t, mode, seed = int(sys.argv[1]), sys.argv[2], sys.argv[3] if len(sys.argv) > 3 else '1'
sys.argv = [sys.argv[0], str(t), '0', seed, '1']
from bad_states import *
idx = {u: n for n, u in enumerate(L)}; FULL = set(L); rank = len(WU)-len(BK); need = len(L)-rank
minus = lambda u, m: tuple(v-(n == m) for n, v in enumerate(u)); plus = lambda u, m: tuple(v+(n == m) for n, v in enumerate(u))
bits = lambda S: sum(1 << idx[x] for x in S); unbits = lambda b: {x for x in L if b >> idx[x] & 1}; ALL = bits(L); base = {}; lk = {}
def is_basis(h):
    if h not in base: base[h] = solve(BK | unbits(h), WU)
    return base[h]
def link(hp, c, i, j):
    """hp = H + {d, g}: H + partner of c (both bases)"""
    if (hp, c, i, j) not in lk:
        k = 3-i-j; d, g = minus(c, i), minus(c, j); B = BK | unbits(hp); p = minus(d, j); M = is_basis(hp & ~(1 << idx[d])); r = solve(B-{d, g}, WU-{p}, M) is not None
        if not r and c[k]: h, b = minus(g, k), minus(d, k); r = solve(B-{d, g, minus(p, k)}, WU-{h, b}, M) is not None
        lk[hp, c, i, j] = r
    return lk[hp, c, i, j]
def components(C):
    C = sorted(C); opts = [[(m, 1 << idx[minus(c, m)]) for m in range(3) if c[m]] for c in C]; states = [((), 0)]
    for o in opts: states = [(M+(m,), F | b) for M, F in states for m, b in o if not F & b]
    good = {M: F for M, F in states if is_basis(ALL & ~F) is not None}
    if not good: return None
    par = {M: M for M in good}; left = len(good)
    def find(x):
        while par[x] != x: par[x] = par[par[x]]; x = par[x]
        return x
    pos = {c: n for n, c in enumerate(C)}; tris = [[pos[minus(q, m)] for m in range(3)] for q in {plus(c, 0) for c in C} if all(q[m] and minus(q, m) in pos for m in range(3))]
    later = []
    for M, F in good.items():
        for n, m in enumerate(M):
            for m2 in range(m+1, 3):
                N = M[:n]+(m2,)+M[n+1:]
                if N in good:
                    if find(M) != find(N):
                        if link((ALL & ~F) | 1 << idx[minus(C[n], m)], C[n], m, m2): par[find(M)] = find(N); left -= 1
        for tr in tris:
            if all(M[tr[m]] == (m+1) % 3 for m in range(3)):
                N = list(M)
                for m in range(3): N[tr[m]] = (m+2) % 3
                N = tuple(N); assert N in good
                if find(M) != find(N): par[find(M)] = find(N); left -= 1
    return len(good), left, good, find
if __name__ == '__main__':
    st = Counter(); t0 = time.time(); bad = []; big = 0; box = tuple(x+1 for x in FAR) if 'FAR' in os.environ else 'none'
    def sets():
        if mode == 'all': yield from combinations(LT, need)
        else:
            while time.time()-t0 < float(mode):
                w = [rnd.choice((0, 0, 1, 2, 3, -1, -2)) for _ in range(3)]; nz = rnd.choice((.01, .5, 2, 6, 50)); yield tuple(sorted(sorted(LT, key=lambda u: sum(x*y for x, y in zip(w, u))+rnd.random()*nz)[:need]))
    for C in sets():
        r = components(C)
        if r is None: st['no tiling'] += 1; continue
        st['sets C'] += 1; st['matchings'] += r[0]; big = max(big, r[0])
        if r[1] > 1: st['DISCONNECTED'] += 1; bad.append(C); (len(bad) < 4) and print('DISCONNECTED', C, r[:2], flush=True)
    print('t', t, 'box', box, 'cells in C', need, 'rank', rank, dict(st), 'largest graph', big, f'{time.time()-t0:.0f}s', flush=True)
