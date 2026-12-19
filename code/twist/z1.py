"""Paths in the window |Tw| <= 1 for the 4x4x4 box. See notes/DUPLEX.md."""
from itertools import permutations, product, count
from heapq import heappop, heappush

import landscape as ls

_, pos, idx, squares, hexes = ls.setup(4,4,4)
vertical = bytes(i ^ 16 for i in range(64))
isolated = bytes([
    1,0,6,19,8,21,2,11,4,13,26,7,28,9,15,14,20,18,17,3,16,5,23,22,25,24,10,31,12,30,29,27,
    48,37,35,34,40,33,54,43,36,57,46,39,45,44,42,63,32,50,49,55,53,52,38,51,60,41,59,58,56,62,61,47])
medium = bytes([
    1,0,3,2,8,21,7,6,4,10,9,27,13,12,15,14,20,18,17,23,16,5,26,19,28,29,22,11,24,25,31,30,
    33,32,35,34,40,53,54,43,36,57,46,39,45,44,42,63,52,50,49,55,48,37,38,51,60,41,59,58,56,62,61,47])


def orbit(t):
    for perm in permutations(range(3)):
        for mask in product((0,3), repeat=3):
            p = [idx(*(x[j]^d for j,d in zip(perm,mask))) for x in pos]
            u = bytearray(64)
            for i,k in enumerate(p):
                u[k] = p[t[i]]
            yield bytes(u)


def component(t):
    seen, stack = {t}, [t]
    while stack:
        for _,u in ls.moves(stack.pop(),squares,[]):
            if u not in seen:
                seen.add(u)
                stack.append(u)
    return seen


def walk(t):
    pq = [(0,0,t)]
    serial = count(1)
    prev = {t: None}
    while pq:
        _,_,x = heappop(pq)
        if x == vertical:
            path = []
            while x is not None:
                path.append(x)
                x = prev[x]
            return path[::-1]
        for kind,u in ls.moves(x,squares,hexes):
            if u in prev or (kind == 't' and abs(ls.twist4(u,pos)) > 4):
                continue
            prev[u] = x
            heappush(pq,(sum(a != b for a,b in zip(u,vertical)),next(serial),u))
    raise ValueError('no walk')


def verify(t):
    assert len(t) == 64 and all(t[q]==p and sum(abs(a-b) for a,b in zip(pos[p],pos[q]))==1
                                for p,q in enumerate(t))
    assert ls.twist4(t,pos) == 0
    path = walk(t)
    assert path[0] == t and path[-1] == vertical
    trits = 0
    for a,b in zip(path,path[1:]):
        kind, = [kind for kind,u in ls.moves(a,squares,hexes) if u == b]
        x,y = ls.twist4(a,pos),ls.twist4(b,pos)
        assert y in (-4,0,4) and abs(y-x) == (4 if kind == 't' else 0)
        trits += kind == 't'
    print(len(path)-1, 'moves,', trits, 'trits')


if __name__ == '__main__':
    singles = sorted(set(orbit(isolated)))
    assert len(singles) == 12
    for t in singles:
        assert not any(ls.moves(t,squares,[]))
        verify(t)
    first = component(medium)
    assert len(first) == 283044
    other = next(t for t in orbit(medium) if t not in first)
    second = component(other)
    assert len(second) == 283044 and first.isdisjoint(second)
    for t in (medium,other):
        verify(t)
    print('all 14 starts reached the vertical tiling')
