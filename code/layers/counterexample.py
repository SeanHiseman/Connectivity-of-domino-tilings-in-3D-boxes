"""Peeling one cell at a time fails: the region of Section 3 in notes/LAYERS.md (8x8x8 box, cell (6,3,6)).   usage: python counterexample.py
Checks that the region occurs, and lists every tiling that flips and trits reach from a tiling with c-d and from one with c-g."""
from itertools import product
from layers import solve, region_moves
H = {(0, 0, 5), (0, 1, 4), (0, 2, 3), (0, 3, 2), (0, 4, 1), (1, 3, 1), (2, 3, 0), (3, 2, 0), (4, 1, 0), (5, 0, 0)}; c, d, g, f = (1, 4, 1), (0, 4, 1), (1, 3, 1), (1, 4, 0); t = 6
R = {u for u in product(range(8), repeat=3) if sum(u) <= t-2} | H | {c}; parity = lambda S, p: {u for u in S if sum(u) % 2 == p}
for side in (7, 8):
    rest = set(product(range(side), repeat=3))-R; T = solve(parity(rest, 1), parity(rest, 0)); ok = T is not None and all(max(sum(a), sum(b)) >= t for a, b in T.items())
    print(f'{side}x{side}x{side}: the other cells have a tiling in which every domino meets layer {t} or a lower level:', ok)
moves = region_moves(R); print('cells', len(R), 'possible flips and trits', len(moves), 'f is missing', f not in R)
for name, y in (('c-d', d), ('c-g', g)):
    V = R-{c, y}; T = solve(parity(V, 1), parity(V, 0)); start = frozenset([frozenset(q) for q in T.items()]+[frozenset((c, y))]); seen = {start}; todo = [start]
    for X in todo:
        for a, b in moves:
            for p, q in ((a, b), (b, a)):
                if p <= X and (X-p) | q not in seen: seen.add((X-p) | q); todo.append((X-p) | q)
    print(f'from a tiling with {name}: {len(seen)} tilings in the component,', sum(frozenset((c, d)) in X for X in seen), 'with c-d,', sum(frozenset((c, g)) in X for X in seen), 'with c-g')
