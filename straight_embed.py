# Soundness test of the Theorem 17 formula on real height classes.  Each class of an L x M base (L even) is
# extended to the plane as in the proof, placed in the 14x14 window at its first maximum of |psi|, and every
# variable of straight_window.formula is set from the real tiling.  Checks:
#  (1) every clause other than the push clauses is satisfied;
#  (2) every move the formula asserts (push condition true) is a real push of that sign (Proposition 8 via
#      pushes_at), so the violated push clauses are exactly real pushes toward zero.
# usage: python straight_embed.py L M step     (tests every step-th class)
import sys
from pathlib import Path
import numpy as np
from collections import Counter
REPO = str(Path(__file__).resolve().parent)
sys.path.insert(0, REPO)
from classenum import enum_classes, to_tiling
from classlocal import Model
from steep_random import pushes_at
from central import Board

# The trusted formula, with the push clauses tagged and the variable maps returned.
src = open(Path(REPO, 'straight_window.py'), encoding='utf-8').read()
src = src.split("def check(")[0]
old_push = "            add(*[-v for v in cond], B[a][0] if d*s > 0 else -B[a][1])"
assert src.count(old_push) == 1
src = src.replace(old_push, "            PUSH.append((len(clauses), a, d*s, tuple(cond)))\n" + old_push)
src = src.replace("    return total, clauses", "    return total, clauses, (actual, U, W, V, available, B)")
ns = {'PUSH': []}
exec(compile(src, 'straight_window_tagged', 'exec'), ns)
orig = {}
exec(compile(open(Path(REPO, 'straight_window.py'), encoding='utf-8').read().split("if __name__")[0], 'sw', 'exec'), orig)

L, M, STEP = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
assert L % 2 == 0
F = {}
for x0 in (6, 7):
    for y0 in (6, 7):
        ns['PUSH'].clear()
        total, clauses, maps = ns['formula'](x0, y0)
        assert clauses == orig['formula'](x0, y0)[1]          # same formula as the trusted script
        width = max(len(c) for c in clauses)
        A = np.zeros((len(clauses), width), dtype=np.int64)  # literal 0 = padding, always false
        for r, c in enumerate(clauses): A[r, :len(c)] = c
        F[x0, y0] = (total, A, maps, list(ns['PUSH']))

model = Model(L, M); B0 = Board(L, M); W1 = L + 1
N = 14
def partner_ext(x, y, z, q):
    """partner cell of (x, y, z) in the plane extension; ('v', z2) for vertical."""
    if 0 <= x < L and 0 <= y < M:
        c = q[x + L * (y + M * z)]
        cx, cy, cz = c % L, (c // L) % M, c // (L * M)
        return ('v', cz) if cz != z else ('h', cx, cy)
    if z == 0: return ('h', x + 1 if x % 2 == 0 else x - 1, y)
    return ('v', 2 if z == 1 else 1)

def m_edge(a, b, q):
    return sum(sg for z, sg in ((0, 1), (1, -1), (2, 1)) if partner_ext(*a, z, q) == ('h', *b))

def H_of(q):
    """H on the corners of the box, by the step rule of Section 1 (Board convention)."""
    h = [0] * B0.nc
    for u, v, k, d in B0.tree:
        p, r, e, s = B0.steps[k]
        m = 0
        if e is not None:
            a, b = e; m = m_edge((a % L, a // L), (b % L, b // L), q)
        h[v] = h[u] + d * s * (1 - 4 * m)
    return h

straight = [s + 1 if (s % L) % 2 == 0 else s - 1 for s in range(L * M)]
H0 = B0.height(straight)
st = Counter()
idx = [0]
def cb(state):
    idx[0] += 1
    if idx[0] % STEP: return
    q = model.clean(to_tiling(L, M, state)); ss = model.single_strands(q); hm = model.box.height(q)
    H = H_of(q)
    psi = {(c % W1, c // W1): (H[c] - H0[c]) for c in range(B0.nc)}
    assert all(v % 4 == 0 for v in psi.values())
    psi = {k: v // 4 for k, v in psi.items()}
    K = max(abs(v) for v in psi.values())
    if K == 0: st['planar straight class'] += 1; return
    p = min((j, i) for (i, j), v in psi.items() if abs(v) == K); p = (p[1], p[0])
    sgn = 1 if psi[p] > 0 else -1
    x0 = 6 if p[0] % 2 == 0 else 7
    y0 = (6 if p[1] % 2 == 0 else 7) if sgn > 0 else (7 if p[1] % 2 == 0 else 6)
    dx, dy = p[0] - x0, p[1] - y0                          # real = window + (dx, dy)
    assert dx % 2 == 0 and (dy % 2 == 0) == (sgn > 0)
    total, A, (actual, U, W, V, available, Bv), PUSH = F[x0, y0]
    val = np.zeros(total + 1, dtype=bool)
    R = lambda s: (s[0] + dx, s[1] + dy)
    kind = {}
    for s in U:
        x, y = R(s)
        p0, p1 = partner_ext(x, y, 0, q), partner_ext(x, y, 1, q)
        kind[s] = 'W' if p0 == ('v', 1) else ('U' if p1 == ('v', 2) else 'C')
        val[U[s]] = kind[s] == 'U'; val[W[s]] = kind[s] == 'W'
    for (a, b), vs in actual.items():
        for z in range(3):
            val[vs[z]] = partner_ext(*R(a), z, q) == ('h', *R(b))
    for s in V:
        v = kind[s] == 'W'
        if kind[s] == 'U':
            t = partner_ext(*R(s), 0, q)
            tw = (t[1] - dx, t[2] - dy)
            if tw in U and kind[tw] == 'U': v = True
        val[V[s]] = v
    for e, Av in available.items():
        a, b = e
        for z in range(3):
            v = val[actual[e][z]]
            if z in (0, 1) and val[V[a]] and val[V[b]]: v = True
            if z in (1, 2) and kind[a] == 'U' and kind[b] == 'U': v = True
            val[Av[z]] = v
    sig = 1 if sgn > 0 else -1                              # psi_window = sig * psi_real
    for c, ks in Bv.items():
        pw = sig * psi.get(R(c), 0)
        for k, vv in ks.items(): val[vv] = pw >= k
    lit = np.where(A > 0, val[np.abs(A)], ~val[np.abs(A)]) & (A != 0)
    sat = lit.any(axis=1)
    push_rows = {r for r, _, _, _ in PUSH}
    bad_other = [r for r in np.nonzero(~sat)[0] if r not in push_rows]
    st['classes tested'] += 1
    if bad_other:
        st['CLASSES WITH A VIOLATED NON-PUSH CLAUSE'] += 1
        if st['CLASSES WITH A VIOLATED NON-PUSH CLAUSE'] <= 3: print('non-push clause violated', state, bad_other[:5])
    # every asserted move must be real
    real = {}
    for r, cw, dsign, cond in PUSH:
        if not all(val[v] for v in cond): continue
        st['asserted moves'] += 1
        x, y = R(cw)
        if not (0 < x < L and 0 < y < M):
            st['asserted moves outside the box (psi = 0 there)'] += 1; continue
        if (x, y) not in real: real[x, y] = frozenset(pushes_at(model, q, ss, hm, x, y))
        if sig * dsign in real[x, y]: st['asserted moves confirmed by Prop 8'] += 1
        else:
            st['ASSERTED MOVE NOT REAL'] += 1
            if st['ASSERTED MOVE NOT REAL'] <= 3: print('false move', state, (x, y), sig * dsign, real[x, y], cond)
    st['violated push clauses (real pushes toward zero)'] += int(sum(1 for r in push_rows if not sat[r]))
    st['classes with a violated push clause'] += int(any(not sat[r] for r in push_rows))

enum_classes(L, M, cb)
print(L, M, dict(st), flush=True)
