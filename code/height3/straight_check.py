# Check each sufficient push condition against Proposition 8.
import sys
from collections import Counter
from classenum import enum_classes, to_tiling
from classlocal import Model
from straight_window import moves
from random_test import straight

L, M = map(int, sys.argv[1:])
assert L % 2 == 0
model = Model(L, M)
goal = model.box.height(straight(model.box))
counts = Counter()

def check(state):
    q = to_tiling(L, M, state)
    ss = model.single_strands(q)
    h = model.box.height(q)
    psi = [(a-b)//4 for a, b in zip(h, goal)]
    U = [s[0] == 'U' for s in state]
    V = [s[0] == 'W' or (a%L, a//L) in ss for a, s in enumerate(state)]
    counts['classes'] += 1
    found = False
    for j in range(1, M):
        for i in range(1, L):
            a = (j-1)*L + i-1
            sites = [a, a+1, a+1+L, a+L]
            side = [(sites[k], sites[(k+1)%4]) for k in range(4)]
            actual, available = {}, {}
            for b, c in side:
                actual[b,c] = [q[b+z*L*M] == c+z*L*M for z in range(3)]
                available[b,c] = actual[b,c].copy()
                for z, kind in ((0, V), (2, U)):
                    if kind[b] and kind[c]:
                        available[b,c][z] = available[b,c][1] = True
            p = i + (L+1)*j
            s = (-1)**(i+j)
            for prev, e, g, sign in ((p-L-1, side[0], i%2, s), (p-1, side[3], 0, -s)):
                x, y, z = actual[e]
                assert psi[p] - psi[prev] == sign*(g-x+y-z)
            predicted = {s*d for d, cond in moves(sites, side, U, V, actual, available) if all(cond)}
            real = model.local_pushes(q, i, j, h)
            assert predicted <= real
            counts['corners'] += 1
            counts['omitted directions'] += len(real - predicted)
            if any(d*psi[p] < 0 for d in predicted): found = True
    assert found == any(psi)

enum_classes(L, M, check)
print(L, M, counts)
