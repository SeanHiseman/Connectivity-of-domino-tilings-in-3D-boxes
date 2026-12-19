"""Replay the corner argument of notes/EXCURSION.md on real tilings, independently of socks.py.
Run python check_z_rect2.py 3 7
"""
from collections import Counter
import sys

from landscape import setup, tilings, moves, twist4


def check(a, b):
    n, pos, idx, squares, hexes = setup(a, b, 2)
    m = n // 2
    supports = {frozenset(c): c for c in squares + hexes}
    stats = Counter()

    def move(t, *cells):
        cycle = supports[frozenset(cells)]
        fs, ts = ([cycle], []) if len(cells) == 4 else ([], [cycle])
        (_, u), = moves(t, fs, ts)
        return u

    def heights(t):
        # Integrate across east-west edges, with even-to-odd arrows.
        h = {}
        for x in range(a-1):
            level = 0
            for y in range(b):
                i = idx(x, y, 0)
                j = i + m
                level += (-1)**(x+y) * ((t[i] == i+1) - (t[j] == j+1))
                if y < b-1:
                    h[i] = level
            assert level == 0
        return h

    def jewels(t):
        return {i for i in range(m) if t[i] == i+m}

    def corner(t, h, sign):
        high = max(sign*v for v in h.values())
        p = min(i for i in h if sign*h[i] == high)
        r, s, q = p+1, p+a, p+a+1
        H = 0 if t[p] == r else m
        K = m-H
        assert t[p+H] == r+H and t[p+K] == s+K
        if t[q] == q+m:
            assert t[r+K] == r+1+K and h[r] == h[p]
            u = move(t, p, p+m, q, q+m, r+H, s+K)
            assert jewels(u) == (jewels(t) - {q}) | {p}
            assert heights(u) == {**h, p: h[p]-sign}
            assert abs(twist4(t, pos)-twist4(u, pos)) == 4
            return p, H, u, 0
        u = t
        flips = 2
        if t[q+H] == s+H:
            u = move(t, p+H, r+H, s+H, q+H)
            d = s
        else:
            if t[q+K] != r+K:
                assert t[r+K] == r+1+K and t[q+K] == q+1+K
                u = move(t, r+K, r+1+K, q+K, q+1+K)
                flips = 3
            u = move(u, p+K, r+K, s+K, q+K)
            d = r
        u = move(u, p, p+m, d, d+m)
        assert jewels(u) == jewels(t) | {p, d}
        assert twist4(t, pos) == twist4(u, pos)
        return p, H, u, flips

    for t in tilings(a, b, 2):
        if any(t[i]+m == t[i+m] for i in range(m)):
            stats['double'] += 1
            continue
        h = heights(t)
        if not any(h.values()):
            assert len(jewels(t)) == m
            stats['vertical'] += 1
            continue
        for sign in (1, -1):
            if not any(sign*v > 0 for v in h.values()):
                continue
            p, H, u, f = corner(t, h, sign)
            if f:
                stats[f'{f} flips'] += 1
                continue
            r, s, q = p+1, p+a, p+a+1
            K = m-H
            p2, H2, v, g = corner(u, heights(u), sign)
            assert (p2, H2) == (r, K)
            if g:
                stats[f'trit + {g} flips'] += 1
                continue
            # Two trits and the four-flip replacement must end at the same tiling.
            w = move(t, q, q+m, q+1, q+1+m)
            w = move(w, r+K, r+1+K, q+K, q+1+K)
            w = move(w, p+K, r+K, s+K, q+K)
            w = move(w, p, p+m, r, r+m)
            assert w == v and twist4(t, pos) == twist4(v, pos)
            assert jewels(v) == (jewels(t) - {q, q+1}) | {p, r}
            stats['slide'] += 1
    print(a, b, stats, flush=True)


if __name__ == '__main__':
    check(*map(int, sys.argv[1:]))
