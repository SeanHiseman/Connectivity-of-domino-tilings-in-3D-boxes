"""Aligned vertical ascent: are the superlevel sets {V >= v} connected under flips and trits,
where V counts z-dominoes on floors 2k, 2k+1 (all verticals when N = 2)?
Usage: python va_test.py L M N (N even)."""
import sys

from landscape import setup, tilings, twist4, moves, find


def main(L, M, N):
    n, pos, idx, squares, hexes = setup(L, M, N)
    T = tilings(L, M, N)
    ix = {t: i for i, t in enumerate(T)}
    V = [sum(1 for c in range(n) if pos[c][2] % 2 == 0 and t[c] == c + L * M) for t in T]
    order = sorted(range(len(T)), key=lambda i: -V[i])
    par = list(range(len(T)))
    added = [False] * len(T)
    comps = 0
    fails = []
    k = 0
    while k < len(order):
        v = V[order[k]]
        level = []
        while k < len(order) and V[order[k]] == v:
            level.append(order[k]); k += 1
        for i in level:
            added[i] = True; comps += 1
        for i in level:
            for _, u in moves(T[i], squares, hexes):
                j = ix[u]
                if added[j]:
                    ri, rj = find(par, i), find(par, j)
                    if ri != rj:
                        par[ri] = rj; comps -= 1
        if comps != 1:
            top = find(par, order[0])
            bad = sorted({find(par, i) for i in order[:k] if find(par, i) != top})
            sizes = [sum(1 for i in order[:k] if find(par, i) == b) for b in bad]
            fails.append((v, comps, sizes[:5], [twist4(T[b], pos) // 4 for b in bad[:5]]))
    print(f'{L}x{M}x{N}: {len(T)} tilings, max V {V[order[0]]};',
          'superlevels all connected' if not fails else f'disconnected levels (v, comps, sizes, twists): {fails[:6]}')


if __name__ == '__main__':
    main(*map(int, sys.argv[1:]))
