"""Check the middle-gap obstruction and one-excursion exits in notes/EXCURSION.md §6."""
from landscape import moves, twist4
from z1 import component, hexes, isolated, medium, orbit, pos, squares, walk


def crossings(t):
    return sum(t[i] == i+16 for i in range(16, 32))


def check():
    first = component(medium)
    second = component(next(t for t in orbit(medium) if t not in first))
    assert first.isdisjoint(second)
    for c in (first, second):
        assert len(c) == 283044 and twist4(next(iter(c)), pos) == 0
        assert sum(not crossings(t) for t in c) == 32768
    singles = set(orbit(isolated))
    shifted = {t for t in singles if crossings(t)}
    assert len(singles) == 12 and len(shifted) == 8
    for t in singles:
        assert twist4(t, pos) == 0 and not any(moves(t, squares, []))
    for t in shifted:
        assert crossings(t) == 4
        # No first trit followed by any number of flips can decrease the count.
        targets = [u for _, u in moves(t, [], hexes)]
        assert len(targets) == 16
        for u in targets:
            c = component(u)
            assert len(c) == 236 and min(map(crossings, c)) == 4
        # The return trit opens a flip component containing a split tiling.
        path = walk(t)[:5]
        assert path[0] == t and (path[-1] in first or path[-1] in second)
        for x, y, k in zip(path, path[1:], 'tfft'):
            assert (k, y) in moves(x, squares, hexes)
            assert crossings(y) == 4
            assert abs(twist4(y, pos)) in (0, 4)
    print('Both components of size 283044 contain split tilings. Four singletons are split.')
    print('The other eight need the return trit. All can then split by flips.')


if __name__ == '__main__':
    check()
