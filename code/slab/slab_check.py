"""Check the proof of notes/SLAB.md on every small slab where the search fails, and on 50 larger slabs from samples.json."""
import json
from pathlib import Path
from collections import Counter, deque
from itertools import product

from slab import Base, lreach, rect, slab_tilings
from slab_window import replay


def board(a, b):
    B = Base(rect(a, b), floors=2)
    B.nb = [[] for _ in B.sites]
    for p, q in B.edges:
        B.nb[p].append(q)
        B.nb[q].append(p)
    return B


def bond(B, t, p, q):
    return t[p] == q or t[p+B.s] == q+B.s


def levels(B, t, start):
    """Start at the white end to compute distances TO that end."""
    d = [B.s] * B.s
    d[start] = 0
    queue = deque([start])
    while queue:
        p = queue.popleft()
        for q in B.nb[p]:
            free = (B.colour[p] == B.colour[start] or bond(B, t, p, q)
                    or (t[p] == p+B.s and t[q] == q+B.s))
            cost = d[p] + (not free)
            if d[q] > cost:
                d[q] = cost
                (queue.appendleft if free else queue.append)(q)
    return d


def cleanup(B, t):
    u = bytearray(t)
    s = B.s
    for p, q in B.edges:
        if u[p] == q and u[p+s] == q+s:
            u[p], u[q], u[p+s], u[q+s] = p+s, q+s, p, q
            assert bytes(u) in B.flips(t)
            t = bytes(u)
    return t


def check_edges(B, t, defects, counts):
    """Check every tight paid step, in both orientations of the board."""
    x, y, h, k = defects
    f, g = levels(B, t, x), levels(B, t, y)
    D = f[y]
    assert D == g[x] and D > 0
    assert f[h] == 0 and g[k] == 0
    trits = {}
    s = B.s
    for u in B.trits(t):
        w, = (i for i in range(s) if t[i] == i+s and u[i] != i+s)
        p, = (i for i in range(s) if t[i] != i+s and u[i] == i+s)
        trits[w, p] = u

    def step(p, a, b):
        # Translate p by the vector a -> b.
        x, y = B.sites[p]
        i, j = B.sites[a]
        u, v = B.sites[b]
        return B.sid[x+u-i, y+v-j]

    def perpendicular(p, q):
        return [a for a in B.nb[p] if bond(B, t, p, a)
                and len(set(B.nb[a]) & set(B.nb[q])) == 2]

    def tight(w, q):
        return (f[w]+1+g[q] == D and f[q] == f[w]+1 and g[w] == g[q]+1)

    def push(w, q, d):
        # Local colours are reversed when the jewel is at the head.
        assert t[w] == w+s and t[q] != q+s
        assert any(d[c] == d[w] for c in B.nb[w])
        choices = perpendicular(q, w)
        assert choices
        for a in choices:
            r = step(w, q, a)
            assert d[r] == d[a] == d[q] and t[r] != r+s
            if bond(B, t, r, a):
                p = a
                counts['direct'] += 1
            else:
                b = step(w, q, w)
                p = step(b, w, r)
                c = step(w, r, w)
                assert d[c] == d[w] and d[step(b, r, w)] <= d[w]
                assert d[b] == d[p] == d[q]
                assert bond(B, t, r, p) and bond(B, t, b, p)
                counts['indirect'] += 1
            u = trits[w, p]
            assert abs(f[p]-f[w]) == 1
            assert levels(B, u, x)[y] < D
            assert u == cleanup(B, u)

        return u

    first = None
    for w in range(s):
        if not B.colour[w]:
            continue
        for q in B.nb[w]:
            if not tight(w, q):
                continue
            a, b = w, q
            length = 0
            while t[a] != a+s and t[b] != b+s:
                assert a not in defects and b not in defects
                side, = perpendicular(a, b)
                back, = perpendicular(b, a)
                assert back == step(b, side, a)
                assert bond(B, t, a, step(a, b, a)) and bond(B, t, b, step(b, a, b))
                if length % 2 == 0:
                    a = step(b, a, side)
                else:
                    b = step(a, b, back)
                assert tight(a, b) and f[a] == f[w]
                length += 1
                assert length < s
            counts['longest staircase'] = max(counts['longest staircase'], length)
            u = push(a, b, f) if t[a] == a+s else push(b, a, g)
            if f[w] == 0:
                first = u
    assert first is not None
    return first


def check(B, t, defects, counts):
    x, y, h, k = defects
    d = levels(B, t, x)
    assert d[y] > 0 and not lreach(B, t, x, y)
    counts['sealed'] += 1
    u = cleanup(B, t)
    cost = levels(B, u, x)[y]
    assert cost <= d[y]
    if not cost:
        counts['cleanup opens'] += 1
    while cost:
        u = check_edges(B, u, defects, counts)
        cost = levels(B, u, x)[y]
    assert lreach(B, u, x, y)
    replay(B, u, x, y)


def small(a, b):
    B = board(a, b)
    black, white = [[p for p in range(B.s) if B.colour[p] == c] for c in range(2)]
    counts = Counter()
    for x, y, h, k in product(black, white, black, white):
        if y in B.nb[x] or k in B.nb[h]:
            # h and k are on opposite sides of any cut, h black and k white.
            continue
        for t in slab_tilings(B, (h, k), (x, y)):
            if not lreach(B, t, x, y):
                check(B, t, (x, y, h, k), counts)
    print(a, b, dict(counts), flush=True)
    return counts['sealed']


if __name__ == '__main__':
    for a, b, n in [(2, 5, 2), (3, 4, 2), (3, 5, 60), (4, 4, 3136)]:
        assert small(a, b) == n
    for n in (8, 10):
        B, counts = board(n, n), Counter()
        for size, t, defects in json.loads(Path(__file__).with_name('samples.json').read_text()):
            if size != n:
                continue
            t = bytes.fromhex(t)
            x, y, h, k = defects
            assert [B.colour[p] for p in defects] == [0, 1, 0, 1]
            assert {i for i, j in enumerate(t) if i == j} == {x+B.s, y+B.s, h, k}
            assert all(t[j] == i and (i == j or max(i, j) in B.fwd[min(i, j)]) for i, j in enumerate(t))
            assert levels(B, t, x)[y] >= 2
            check(B, t, defects, counts)
        print(n, n, dict(counts), flush=True)
        assert counts['sealed'] == 25
