"""Enumerate the free slab of notes/SLAB.md, and replay the final flips of its section 5."""
from slab import Base, rect, slab_tilings


def replay(B, lower, x, y):
    s = B.s
    # Find a simple path without using exterior dominoes for white-to-black steps.
    parent = {x: None}
    queue = [x]
    for p in queue:
        for q in B.nb[p]:
            if q in parent:
                continue
            if (B.colour[p] and lower[p+s] != q+s
                    and not (lower[p] == p+s and lower[q] == q+s)):
                continue
            parent[q] = p
            queue.append(q)
    path = [y]
    while path[-1] != x:
        path.append(parent[path[-1]])
    path.reverse()

    t = list(lower) + [None]*(2*s)

    def pair(i, j):
        t[i], t[j] = j, i

    for p in (x, y):
        assert lower[p+s] == p+s
        pair(p+s, p+2*s)
    for p in set(range(s)) - set(path):
        pair(p+2*s, p+3*s)
    for i, (p, q) in enumerate(zip(path, path[1:])):
        z = 3 - i%2
        pair(p+z*s, q+z*s)
    assert all(t[j] == i for i, j in enumerate(t))

    def flip(p, q, z, vertical):
        a, b = p+z*s, q+z*s
        c, d = b+s, a+s
        assert q in B.nb[p]
        if vertical:
            b, d = d, b
        assert t[a] == b and t[c] == d
        pair(a, d)
        pair(b, c)

    for p, q in zip(path[1::2], path[2::2]):
        if t[p+s] != q+s:
            flip(p, q, 0, True)
        flip(p, q, 1, False)
    for p, q in zip(path[::2], path[1::2]):
        flip(p, q, 1, True)
    assert not any(t[p+s] == p+2*s for p in range(s))
    assert all(t[j] == i for i, j in enumerate(t))


def free_slab(a, b):
    B = Base(rect(a, b), floors=2)
    total = pairs = 0
    for x in range(B.s):
        for y in range(B.s):
            if B.colour[x] or not B.colour[y]:
                continue
            left = set(slab_tilings(B, (), (x, y)))
            pairs += 1
            total += len(left)
            stack = [left.pop()]
            while stack:
                t = stack.pop()
                for moves in (B.flips, B.trits):
                    for u in moves(t):
                        if u in left:
                            left.remove(u)
                            stack.append(u)
            assert not left
    print(a, b, pairs, total, flush=True)


if __name__ == '__main__':
    for a, b in [(1, 8), (2, 5), (3, 4), (3, 5), (4, 4)]:
        free_slab(a, b)
