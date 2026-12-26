"""The two examples of the paper, checked: the line on a 4x4 slab, and the slab on 3x4 with excess 2 and no move."""
from moves import *
from itertools import product

def read(A, B):
    """two floors as lists of rows, top row first; > < ^ v point to the partner, V vertical, O hole"""
    b, a = len(A), len(A[0]); D = {'>': (1, 0), '<': (-1, 0), '^': (0, 1), 'v': (0, -1)}
    F = [{(x, b-1-r): (c if c in 'VO' else (x + D[c][0], b-1-r + D[c][1])) for r, row in enumerate(Z) for x, c in enumerate(row)} for Z in (A, B)]
    valid(F, a, b); return a, b, F
LINE = read(['vVvv', '^v^^', 'V^vv', '><^^'], ['vV><', '^><v', 'V><^', '><><'])
FROZEN = read(['VOV', 'OvO', 'O^O', 'VOV'], ['VvV', 'v^v', '^v^', 'V^V'])

def all_moves(F, a, b):
    """every flip and trit of a slab: choose 2 or 3 dominoes inside a 2x2x2 block and rebuild the block's covered cells"""
    out = set(); D = cells(F)
    for i, j in product(range(1, a), range(1, b)):
        C = {(s, z) for s in ring((i, j)) for z in (0, 1)}
        inn = [e for e in D if e <= C]
        for m in (2, 3):
            for pick in combinations(inn, m):
                X = frozenset().union(*pick)
                for new in fill(X):
                    if not set(new) & set(pick):
                        ext = [len({(x, y, z)[i] for (x, y), z in X}) for i in range(3)]
                        if m == 2 and sorted(ext) == [1, 2, 2] or m == 3 and len({axis(e) for e in pick}) == 3:
                            out.add(frozenset((D - set(pick)) | set(new)))
    return out
from itertools import combinations
def axis(e):
    (p, z), (q, w) = tuple(e); return 2 if z != w else 0 if p[0] != q[0] else 1
def fill(X):
    if not X: yield (); return
    c = min(X); (x, y), z = c
    for (p, w) in (((x+1, y), z), ((x, y+1), z), ((x, y), z+1)):
        if (p, w) in X:
            for r in fill(X - {c, (p, w)}): yield (frozenset((c, (p, w))),) + r

if __name__ == '__main__':
    a, b, F = LINE
    for seed in range(200):
        P = pairing(F, a, b, random.Random(seed))
        L = [l for l in lines(F, a, b, P) if l[2][0] == (1, 3) and l[2][-1] == (0, 1)]
        for S, T, f, vs in L:
            if len(f) == 6: break
        else: continue
        break
    print('line', f, 'vertices', vs, 'verticals', verticals(F))
    R = carry(F, f); print([(k, w) for k, w, _ in R.log], 'verticals after', verticals(R.F))
    print('moves of the 4x4 slab:', len(all_moves(F, a, b)))
    a, b, F = FROZEN
    h = [(s, z) for z in (0, 1) for s in F[z] if F[z][s] == 'O']
    print('frozen 3x4: excess', 2*len(verticals(F)) - len(h), 'moves', len(all_moves(F, a, b)))
    for seed in range(50):
        P = pairing(F, a, b, random.Random(seed))
        L = lines(F, a, b, P)
        assert not any(S[0] == T[0] == 'S' and F[0][S[1]] == F[0][T[1]] == 'V' for S, T, _, _ in L)
    print('  lines', len(L), 'none joins two verticals')
