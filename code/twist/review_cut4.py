"""Black-box checks of notes/MIDDLECUT.md using landscape.py only.

python review_cut4.py family     check the printed b=7 tiling of notes/MIDDLECUT.md section 1 and the
                                 twist-zero property of split tilings of 2 x b x 4, b <= 5
python review_cut4.py a b        exhaustive test of the replacement conjecture on a x b x 4:
                                 every flip component with min D > 0 has one trit edge to a
                                 component with smaller lexicographic min of (D, -O)
"""
import sys
from collections import defaultdict
from landscape import setup, tilings, twist4, moves, find

FAMILY7 = """\
+v -+ v- ><
v^ >< ^+ v-
^+ v- >< ^v
>< ^v +v -^
+v -^ v^ ><
v^ >< ^v ><
^+ +- -^ ><"""


def counts(t, pos, L, M):
    """D = verticals between floors 1 and 2, O = verticals between 0-1 or 2-3."""
    D = O = 0
    for c in range(len(t)):
        z = pos[c][2]
        if t[c] == c + L * M:
            if z == 1:
                D += 1
            elif z in (0, 2):
                O += 1
    return D, O


def family():
    L, M, N = 2, 7, 4
    n, pos, idx, squares, hexes = setup(L, M, N)
    step = {'>': (1, 0, 0), '<': (-1, 0, 0), 'v': (0, 1, 0), '^': (0, -1, 0), '+': (0, 0, 1), '-': (0, 0, -1)}
    t = [-1] * n
    for y, line in enumerate(FAMILY7.splitlines()):
        for z, tok in enumerate(line.split()):
            for x, ch in enumerate(tok):
                dx, dy, dz = step[ch]
                t[idx(x, y, z)] = idx(x + dx, y + dy, z + dz)
    assert all(t[t[c]] == c and t[c] != c for c in range(n)), 'not a tiling'
    t = bytes(t)
    D, O = counts(t, pos, L, M)
    w = twist4(t, pos)
    assert w % 4 == 0
    print(f'b=7 tiling of notes/MIDDLECUT.md: valid, D={D}, twist {w // 4} (predicted: |twist| = k = 3)')
    for b in range(2, 6):
        n2, pos2, *_ = setup(2, b, 4)
        half = tilings(2, b, 2)
        tw = set()
        for s in half:
            for u in half:
                full = list(s) + [c + 2 * b * 2 for c in u]
                tw.add(twist4(bytes(full), pos2) // 4)
        print(f'2x{b}x4: all {len(half) ** 2} split tilings have twist in {sorted(tw)}')


def conjecture(a, b):
    n, pos, idx, squares, hexes = setup(a, b, 4)
    T = tilings(a, b, 4)
    ix = {t: i for i, t in enumerate(T)}
    flips = [[] for _ in T]
    trits = [[] for _ in T]
    for i, t in enumerate(T):
        for kind, u in moves(t, squares, hexes):
            (flips if kind == 'f' else trits)[i].append(ix[u])
    key = [(lambda d, o: (d, -o))(*counts(t, pos, a, b)) for t in T]
    par = list(range(len(T)))
    for i in range(len(T)):
        for j in flips[i]:
            ri, rj = find(par, i), find(par, j)
            if ri != rj:
                par[ri] = rj
    comp = [find(par, i) for i in range(len(T))]
    P = defaultdict(lambda: (10**9, 0))
    for i, c in enumerate(comp):
        P[c] = min(P[c], key[i])
    adj = defaultdict(set)
    for i in range(len(T)):
        for j in trits[i]:
            adj[comp[i]].add(comp[j])
    positive = [c for c in P if P[c][0] > 0]
    bad = [c for c in positive if not any(P[d] < P[c] for d in adj[c])]
    print(f'{a}x{b}x4: {len(T)} tilings, {len(P)} flip components, {len(positive)} with min D > 0; '
          f'one-trit improvement of lexmin(D,-O) fails for {len(bad)}')
    assert not bad


if __name__ == '__main__':
    if sys.argv[1] == 'family':
        family()
    else:
        conjecture(int(sys.argv[1]), int(sys.argv[2]))
