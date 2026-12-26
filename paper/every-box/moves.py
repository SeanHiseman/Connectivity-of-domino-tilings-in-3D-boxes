"""The moves of Lemma 4. Every change is checked to be one flip or one trit on the cells."""
from slab import *

def cells(F):
    D = set()
    for z in (0, 1):
        for s, p in F[z].items():
            if isinstance(p, tuple): D.add(frozenset(((s, z), (p, z))))
            elif p == 'V': D.add(frozenset(((s, 0), (s, 1))))
    return D

def kind(F, G):
    """'flip' or 'trit' if G comes from F by one, else an error"""
    A, B = cells(F), cells(G); old, new = A - B, B - A
    co, cn = set().union(*old), set().union(*new)
    assert co == cn and len(old) == len(new)
    pts = [(x, y, z) for (x, y), z in co]
    ext = [max(p[i] for p in pts) - min(p[i] for p in pts) for i in range(3)]
    dirs = [tuple(sorted(abs(p - q) for p, q in zip(*[(x, y, z) for (x, y), z in e])).index(1) for e in old)]
    axis = lambda e: next(i for i in range(3) if len({(x, y, z)[i] for (x, y), z in e}) == 2)
    ax = sorted(axis(e) for e in old)
    if len(old) == 2:
        assert sorted(ext) == [0, 1, 1] and ax[0] == ax[1]; return 'flip'
    assert len(old) == 3 and ext == [1, 1, 1] and ax == [0, 1, 2]; return 'trit'

def put(F, new):
    G = [dict(F[0]), dict(F[1])]
    for c in new:
        if len(c) == 1: G[0][c[0]] = G[1][c[0]] = 'V'
        else: s, t, z = c; G[z][s] = t; G[z][t] = s
    return G

class Run:
    def __init__(self, F): self.F = F; self.log = []
    def do(self, new, what):
        G = put(self.F, new); k = kind(self.F, G); self.F = G; self.log.append((k, what, G))

def verticals(F): return {s for s, p in F[0].items() if p == 'V'}

def step(R, t, t2):
    """the vertical on t moves to t2"""
    F = R.F; p, q = F[0][t2], F[1][t2]
    assert F[0][t] == 'V'
    if p != q: R.do([(t2,), (t, p, 0), (t, q, 1)], 'step')
    else:
        R.do([(t2,), (p,)], 'step'); R.do([(t, p, 0), (t, p, 1)], 'step')

def birth(R, t, t2):
    for z in (0, 1):
        if R.F[z][t] != t2: R.do([(t, t2, z), (R.F[z][t], R.F[z][t2], z)], 'birth')
    R.do([(t,), (t2,)], 'birth')

def carry(F, faces):
    """all births, then the steps, each run in its own direction, then the meetings"""
    R = Run(F); n = len(faces); col = [black(s) for s in faces]; pairs = range(n - 1)
    for i in pairs:
        if not col[i] and col[i+1]: birth(R, faces[i], faces[i+1])
    for i in pairs:
        if col[i] and col[i+1]: step(R, faces[i], faces[i+1])
    for i in reversed(pairs):
        if not col[i] and not col[i+1]: step(R, faces[i+1], faces[i])
    for i in pairs:
        if col[i] and not col[i+1]:
            R.do([(faces[i], faces[i+1], 0), (faces[i], faces[i+1], 1)], 'meeting')
    return R
