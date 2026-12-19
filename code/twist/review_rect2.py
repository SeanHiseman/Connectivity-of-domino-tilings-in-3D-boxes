"""Black-box check of notes/FUNNEL.md on small a x b x 2 boxes, using landscape.py only.

Usage: python review_rect2.py a b

Checks, for every tiling of the a x b x 2 box (vertical = along z):
1. 4*Tw equals +-sum over columns of det(B(p), T(p)) with one global sign.
2. In every flip component with Tw > 0 (< 0), every tiling with the most
   verticals in that component has a down-trit (up-trit).
3. In every Tw = 0 component except the all-vertical one, every vertical
   maximizer has trits of both signs.
4. Every tiling with Tw > 0 and no down-trit reaches, by at most 3 flips, a
   tiling whose vertical set strictly contains its own plus at least two more.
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
    tw = [twist4(t, pos) for t in T]

    def verts(t):
        return frozenset(c for c in range(n) if pos[c][2] == 0 and t[c] == c + a * b)

    # 1. Column determinant formula.
    sign = set()
    for t, w in zip(T, tw):
        s = 0
        for c in range(a * b):
            pb, pt = t[c], t[c + a * b]
            if pb == c + a * b:
                continue
            B = (pos[pb][0] - pos[c][0], pos[pb][1] - pos[c][1])
            P = (pos[pt][0] - pos[c][0], pos[pt][1] - pos[c][1])
            s += B[0] * P[1] - B[1] * P[0]
        if w or s:
            assert abs(w) == abs(s), (w, s)
            sign.add(w // s if s else None)
    assert len(sign) <= 1 and None not in sign, sign

    par = list(range(len(T)))
    for i in range(len(T)):
        for j in flips[i]:
            ri, rj = find(par, i), find(par, j)
            if ri != rj:
                par[ri] = rj
    members = defaultdict(list)
    for i in range(len(T)):
        members[find(par, i)].append(i)
    V = [len(verts(t)) for t in T]
    allv = max(range(len(T)), key=lambda i: V[i])
    assert V[allv] == a * b

    # 2 and 3.
    pos_comp = neg_comp = zero_comp = 0
    for c, mem in members.items():
        w = tw[mem[0]]
        top = max(V[i] for i in mem)
        maxers = [i for i in mem if V[i] == top]
        for i in maxers:
            dirs = {(tw[j] > w) - (tw[j] < w) for j in trits[i]}
            if w > 0:
                assert -1 in dirs, ('no down-trit at a maximizer', T[i])
            elif w < 0:
                assert 1 in dirs, ('no up-trit at a maximizer', T[i])
            elif allv not in mem:
                assert dirs == {-1, 1}, ('twist-zero maximizer lacks a sign', T[i])
        if w > 0: pos_comp += 1
        elif w < 0: neg_comp += 1
        else: zero_comp += 1

    # 4. Constructive claim.
    stuck = 0
    for i in range(len(T)):
        if tw[i] <= 0 or any(tw[j] < tw[i] for j in trits[i]):
            continue
        stuck += 1
        mine = verts(T[i])
        frontier, seen, ok = {i}, {i}, False
        for _ in range(3):
            nxt = set()
            for k in frontier:
                for j in flips[k]:
                    if j not in seen:
                        seen.add(j); nxt.add(j)
            frontier = nxt
            if any(len(verts(T[j])) >= len(mine) + 2 and verts(T[j]) >= mine for j in frontier):
                ok = True
                break
        assert ok, ('three-flip claim fails', T[i])
    print(f'{a}x{b}x2: {len(T)} tilings, components +{pos_comp} 0:{zero_comp} -{neg_comp}, '
          f'formula sign {sign.pop() if sign else "n/a"}, {stuck} positive tilings without down-trit, '
          f'all four checks passed')


if __name__ == '__main__':
    main(int(sys.argv[1]), int(sys.argv[2]))
