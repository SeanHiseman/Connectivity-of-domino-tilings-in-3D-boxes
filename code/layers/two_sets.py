"""Section 7 of notes/LAYERS.md: two sets in a layer (no low walls) that show which conditions are needed.  usage: python two_sets.py
A set S of layer l is called independent if S and the cells of layers l-2, l-4, ... can be matched into the layers l-1, l-3, ...  Imports no other program."""
from itertools import product
E = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (-1, 0, 0), (0, -1, 0), (0, 0, -1)]
def layer(l): return [(a, b, l-a-b) for a in range(l+1) for b in range(l+1-a)]
def independent(l, S):
    mate = {}
    for x0 in [x for k in range(l-2, -1, -2) for x in layer(k)]+sorted(S):
        prev = {}; todo = [x0]; end = None
        for x in todo:
            for e in E:
                w = tuple(p+q for p, q in zip(x, e))
                if min(w) < 0 or sum(w) >= l or w in prev: continue
                prev[w] = x
                if w not in mate: end = w; break
                todo.append(mate[w])
            if end: break
        if not end: return False
        while end:
            x = prev[end]; before = next((w for w, y in mate.items() if y == x), None); mate[end] = x; end = before
    return True
def closure_of_circuit(l, H):
    assert not independent(l, H) and all(independent(l, H-{x}) for x in H)
    I = H-{min(H)}; return I | {u for u in layer(l) if u not in I and not independent(l, I | {u})}
def convex_sets(l, inside):
    """all nonempty sets {v_m <= u_m <= a_m} of layer l contained in `inside`"""
    out = set()
    for v in product(range(l+1), repeat=3):
        for a in product(*(range(x, l+1) for x in v)):
            if sum(v) <= l <= sum(a):
                S = frozenset(u for u in layer(l) if all(p <= q <= r for p, q, r in zip(v, u, a)))
                if S and S <= inside: out.add(S)
    return out
l = 9; rows = {u for u in layer(l) if min(u) == 0}; H = rows-{(l, 0, 0), (0, l, 0)}
assert len(H) == (l+1)**2//4 == 25 and closure_of_circuit(l, H) == rows
conv = convex_sets(l, rows); assert not any(H <= S | T for S in conv for T in conv)
print('layer 9: H has 25 cells = rank, is a circuit, its closure is the three side rows, and no two of the', len(conv), 'convex sets inside them cover H')
l = 11; F = {u for u in layer(l) if min(u[0], u[1]) <= 1 and u[2] <= 8}
assert len(F) == (l+1)**2//4 == 36 and closure_of_circuit(l, F) == F
print('layer 11: the bent band F has 36 cells = rank, is a circuit and is equal to its closure')
