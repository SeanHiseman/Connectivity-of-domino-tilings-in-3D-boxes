"""Check the 7x7x3 example of notes/GOODHEIGHT.md section 4: a valid tiling of Q_3(V) with no flip and no trit, while Q_1(V) has a tiling."""
from itertools import product

PICTURE = """
><><><^  u><><^u  doo^><d
^><><^v  ><><^v^  ^oovo^o
v^><^v^  ^><uv^v  voodovo
^v^uv^v  v^uduv^  ><dod><
v^v><v^  ^v^u><v  ooodoo^
^v><><v  v^v><u^  ooo^odv
v><><><  uv><><v  d><vooo
"""
n = 3
part = {}
missing = set()
for y, row in enumerate(PICTURE.split('\n')[1:-1]):
    for z, floor in enumerate(row.split()):
        for x, c in enumerate(floor):
            step = {'>': (1, 0, 0), '<': (-1, 0, 0), '^': (0, 1, 0), 'v': (0, -1, 0), 'u': (0, 0, 1), 'd': (0, 0, -1)}
            if c == 'o':
                missing.add((x, y, z))
            else:
                part[x, y, z] = tuple(i+j for i, j in zip((x, y, z), step[c]))
assert set(part) | missing == set(product(range(7), range(7), range(n))) and all(z == n-1 for x, y, z in missing)
assert all(part[part[p]] == p for p in part)


def tilings(cells):
    if not cells:
        yield frozenset()
        return
    p = min(cells)
    for i in range(3):
        q = tuple(p[j]+(i == j) for j in range(3))
        if q in cells:
            for t in tilings(cells-{p, q}):
                yield t | {frozenset((p, q))}


# Every flip and trit takes place in a 2x2x2 cube: retile the dominoes inside the cube, changing two or three of them.
moves = 0
for c in product(range(6), range(6), range(n-1)):
    cube = {tuple(i+j for i, j in zip(c, d)) for d in product((0, 1), repeat=3)}
    inside = {frozenset((p, part[p])) for p in cube if part.get(p) in cube}
    cells = frozenset(p for d in inside for p in d)
    moves += sum(1 for t in tilings(cells) if len(t-inside) in (2, 3))
assert moves == 0

# a one-floor tiling of the sites outside V, by augmenting paths
sites = {(x, y) for x, y, z in part if z == n-1}
mate = {}


def augment(p, seen):
    for q in ((p[0]+1, p[1]), (p[0]-1, p[1]), (p[0], p[1]+1), (p[0], p[1]-1)):
        if q in sites and q not in seen:
            seen.add(q)
            if q not in mate or augment(mate[q], seen):
                mate[q] = p
                return True
    return False


black = [p for p in sites if sum(p) % 2 == 0]
assert 2*len(black) == len(sites) and all(augment(p, set()) for p in black)
print(f'tiling of 7x7x3 minus {len(missing)} top cells: valid, no flip, no trit; the pattern also has a one-floor tiling')
