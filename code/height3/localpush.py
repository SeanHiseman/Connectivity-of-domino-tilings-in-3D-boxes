# Local push test (Proposition 8) from the data of one square, independent of the box.
# The square Q_p of an interior corner p = (i, j) has local sites (0,0), (1,0), (1,1), (0,1), i.e. global
# (i-1+x, j-1+y).  Input: their site states (as in classenum) and, for each U-site, whether it ends a
# single-edge strand (its floor-0 partner is a U-site).  Output: the set of directions (+1 raise, -1 lower)
# in which H(p) can be pushed within the class, for a corner with i + j even (negate for i + j odd).
from functools import lru_cache
from itertools import product
from classlocal import Model
from detour import apply

LM = Model(2, 2)
CYC = LM.colcyc[(1, 1)]
idx = LM.idx
QL = [(0, 0), (1, 0), (1, 1), (0, 1)]
DX = ((1, 0), (0, 1), (-1, 0), (0, -1))
SIDES = [(QL[k], QL[(k + 1) % 4]) for k in range(4)]

def column(states):
    p = [-1] * 12
    for (x, y), st in zip(QL, states):
        def link(z, d):
            a, b = x + DX[d][0], y + DX[d][1]
            p[idx(x, y, z)] = idx(a, b, z) if 0 <= a < 2 and 0 <= b < 2 else -1
        if st[0] == 'C':
            for z in range(3): link(z, st[1 + z])
        elif st[0] == 'U':
            link(0, st[1]); p[idx(x, y, 1)] = idx(x, y, 2); p[idx(x, y, 2)] = idx(x, y, 1)
        else:
            link(2, st[1]); p[idx(x, y, 0)] = idx(x, y, 1); p[idx(x, y, 1)] = idx(x, y, 0)
    return p

def kind(p, s):
    c = p[idx(*s, 1)]
    return 'W' if c == idx(*s, 0) else 'U' if c == idx(*s, 2) else 'C'

def mside(p, s, t):
    return sum(sg for z, sg in ((0, 1), (1, -1), (2, 1)) if p[idx(*s, z)] == idx(*t, z))

@lru_cache(maxsize=None)
def local_push(states, single):
    """states: 4 site states in the order QL; single: 4 flags (U-site ending a single-edge strand)."""
    p0 = column(states)
    strands = []                       # (s, t or None): single-edge strands with an end in Q
    for k, (s, st) in enumerate(zip(QL, states)):
        if st[0] == 'U' and single[k]:
            a, b = s[0] + DX[st[1]][0], s[1] + DX[st[1]][1]
            t = (a, b) if 0 <= a < 2 and 0 <= b < 2 else None
            if t is not None and t < s: continue
            strands.append((s, t))
    found = set()
    m0 = [mside(p0, s, t) for s, t in SIDES]
    for choice in product((0, 1), repeat=len(strands)):
        q = list(p0)
        for (s, t), ch in zip(strands, choice):
            if not ch: continue
            for u in ([s] if t is None else [s, t]):
                a, b, c = idx(*u, 0), idx(*u, 1), idx(*u, 2)
                q[a] = b; q[b] = a
                q[c] = -1 if t is None else idx(*(t if u == s else s), 2)
        for F in ([], [0], [1], [2], [3], [0, 2], [1, 3]):
            r = list(q); ok = True
            for k in F:
                s, t = SIDES[k]
                ts, tt = kind(r, s), kind(r, t)
                if ts == tt and ts in 'UW':
                    for z in ((0, 1) if ts == 'W' else (1, 2)):
                        a, b = idx(*s, z), idx(*t, z); r[a] = b; r[b] = a
                else: ok = False; break
            if not ok: continue
            for cy in CYC:
                for sh in (0, 1):
                    u = apply(r, cy, sh)
                    if u is None: continue
                    dm = [mside(u, s, t) - mside(r, s, t) for s, t in SIDES]
                    # sign: with i + j even, the bottom side (k = 0) is crossed by an incoming step
                    sg = {d * (-1 if k in (0, 2) else 1) for k, d in enumerate(dm) if d}
                    if len(sg) == 1: found.add(sg.pop())
    return frozenset(found)

def pushes(states, single, i, j):
    f = local_push(tuple(states), tuple(single))
    return f if (i + j) % 2 == 0 else frozenset(-d for d in f)
