"""Black-box check of notes/EXCURSION.md on small a x b x 2 boxes, using landscape.py only.

Usage: python review_z2.py a b

1. (Section 2, no twist hypothesis.) In every flip component other than that of
   the all-vertical tiling, every tiling maximizing V and then minimizing the
   row sum Y of its verticals has a trit after which at most 3 flips reach V+2.
2. (Z+.) Every twist-0 flip component C other than that of the all-vertical
   tiling has trit -> C' -> trit -> C'' with Tw(C'') = 0 and M(C'') > M(C).
"""
import sys
from collections import defaultdict
from landscape import setup, tilings, twist4, moves, find


def main(a, b):
    n, pos, idx, squares, hexes = setup(a, b, 2)
    T = tilings(a, b, 2)
    ix = {t: i for i, t in enumerate(T)}
    flips = [[] for _ in T]
    trits = [[] for _ in T]
    for i, t in enumerate(T):
        for kind, u in moves(t, squares, hexes):
            (flips if kind == 'f' else trits)[i].append(ix[u])
    tw = [twist4(t, pos) // 4 for t in T]
    jew = [[c for c in range(a * b) if t[c] == c + a * b] for t in T]
    V = [len(j) for j in jew]
    Y = [sum(pos[c][1] for c in j) for j in jew]
    par = list(range(len(T)))
    for i in range(len(T)):
        for j in flips[i]:
            ri, rj = find(par, i), find(par, j)
            if ri != rj:
                par[ri] = rj
    comp = [find(par, i) for i in range(len(T))]
    members = defaultdict(list)
    for i, c in enumerate(comp):
        members[c].append(i)
    M = {c: max(V[i] for i in mem) for c, mem in members.items()}
    top = comp[V.index(a * b)]

    chosen = 0
    for c, mem in members.items():
        if c == top:
            continue
        best = min(Y[i] for i in mem if V[i] == M[c])
        for x in (i for i in mem if V[i] == M[c] and Y[i] == best):
            chosen += 1
            ok = False
            for y in trits[x]:
                frontier, seen = {y}, {y}
                for _ in range(3):
                    frontier = {k for f in frontier for k in flips[f] if k not in seen}
                    seen |= frontier
                if max(V[k] for k in seen) >= M[c] + 2:
                    ok = True
                    break
            assert ok, ('section 2 claim fails', T[x])

    zplus = 0
    for c, mem in members.items():
        if c == top or tw[mem[0]] != 0:
            continue
        mids = {comp[y] for x in mem for y in trits[x]}
        ends = {comp[z] for m in mids for x in members[m] for z in trits[x] if tw[z] == 0}
        assert any(M[e] > M[c] for e in ends), ('Z+ fails', len(mem), M[c])
        zplus += 1
    print(f'{a}x{b}x2: {len(T)} tilings, {len(members)} flip components; section 2 claim held at all '
          f'{chosen} chosen maximizers; Z+ held for all {zplus} smaller twist-0 components')


if __name__ == '__main__':
    main(int(sys.argv[1]), int(sys.argv[2]))
