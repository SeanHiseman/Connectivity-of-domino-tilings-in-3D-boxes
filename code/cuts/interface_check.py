"""Check the optimal upper-interface path in the 12 by 14 by 3 box."""
from barrier import direct, legal, tile, xyz
from verify_lemma import adjacent

# Alternating paths in the common planar matching. Floor sites have ID x+12*y.
paths = [
    [0,12,24,36], [2,1,13,25], [4,3,15,27], [23,22,21,20],
    [41,29,30,18], [47,46,45,57], [61,73,85,97], [65,64,63,51],
    [67,55,56,44], [78,79,80,81], [89,88,87,86], [95,83,71,70],
    [100,112,111,123], [102,103,104,105,117,118], [120,108,109,110],
    [126,114,115,116], [144,145,146,147], [150,149,161,160],
    [165,153,141,140], [167,155,143,142],
]


def check():
    n = 168
    r = {i for i in range(n) if tile[n+i] == 2*n+i}
    m = {i: tile[n+i]-n for i in range(n)
         if tile[n+i]//n == 1 and tile[2*n+i] == tile[n+i]+n}
    assert len(r) == 40 and len(m) == 108
    assert {v for p in paths for v in (p[0], p[-1])} == r
    assert len(set().union(*paths)) == sum(map(len, paths))
    for p in paths:
        assert all(adjacent(xyz(i), xyz(j)) for i, j in zip(p, p[1:]))
        assert all(m[i] == j for i, j in zip(p[1::2], p[2::2]))

    # In any length-three augmentation each of these starts needs site 116.
    for a in (102, 126):
        ends = {d for b, c in m.items() if adjacent(xyz(a), xyz(b))
                for d in r if adjacent(xyz(c), xyz(d))}
        assert ends == {116}
    assert direct() == 54
    assert all(not adjacent(xyz(i), xyz(j)) for i in r for j in r)

    def verticals():
        return sum(j-i == n for i, j in enumerate(tile))

    counts = [verticals()]

    def flip(i, j, opening):
        cycle = [n+i, n+j, 2*n+j, 2*n+i]
        assert legal(cycle) and (tile[n+i] == n+j) == opening
        a, b, c, d = cycle
        if not opening:
            b, d = d, b
        tile[a], tile[d], tile[b], tile[c] = d, a, c, b
        counts.append(verticals())

    for p in paths:
        for i in range(1, len(p)-1, 2):
            flip(p[i], p[i+1], True)
            flip(p[i-1], p[i], False)
        flip(p[-2], p[-1], False)
    assert all(tile[i] >= 2*n for i in range(2*n, 3*n))
    assert (len(counts)-1, counts[0], max(counts), counts[-1]) == (62, 48, 50, 8)
    print('Upper cut verified in 62 flips, with peak 50 and final count 8.')


if __name__ == '__main__':
    check()
