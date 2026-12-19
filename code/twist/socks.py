"""All duplex flip components, contracting doubled edges. See notes/DUPLEX.md.
python socks.py rect 4 6
python socks.py rect 3 7 --z
python socks.py poly 10
"""
from array import array
from collections import Counter
from functools import cache
import sys

DIR = ((1, 0), (0, 1), (-1, 0), (0, -1))


def neighbours(x, y):
    return {(x + dx, y + dy) for dx, dy in DIR}


def square(x, y):
    return ((x, y), (x+1, y), (x+1, y+1), (x, y+1))


def enumerate_socks(D):
    """Yield winding field, jewel mask, twist. Omitted faces have winding 0."""
    cells = sorted(D)
    faces = [p for p in cells if D.issuperset(square(*p))]
    index = {p: i + 1 for i, p in enumerate(faces)}
    finish = [[] for _ in range(len(faces)+1)]
    for j, (x, y) in enumerate(cells):
        corners = [index.get(p, 0) for p in square(x-1, y-1)]
        k = max(corners)
        finish[k].append((*corners, 1 << j, 1 if (x+y) % 2 else -1))
    h = [0] * len(finish)
    # All four incident heights must span at most one level. Alternation
    # would give four edges at this vertex. Constant means a jewel.
    near = [None]
    for i, (x, y) in enumerate(faces, 1):
        near.append({k for dx in (-1, 0, 1) for dy in (-1, 0, 1)
                     if (k := index.get((x+dx, y+dy), 0)) < i})

    def rec(i, jewels, tw):
        if i == len(h):
            yield tuple(h), jewels, tw
            return
        if i:
            prev = [h[k] for k in near[i]]
            choices = range(max(prev)-1, min(prev)+2)
        else:
            choices = (0,)
        for v in choices:
            h[i] = v
            J, w = jewels, tw
            for a, b, c, d, bit, sign in finish[i]:
                if h[a] == h[c] and h[b] == h[d]:
                    if h[a] != h[b]:
                        break
                    J |= bit
                    w += sign * v
            else:
                yield from rec(i+1, J, w)

    return rec(0, 0, 0), faces, cells


def check(D, test_bends=False, test_z=False):
    socks, faces, cells = enumerate_socks(D)
    if test_bends:
        from check_bends import tester
        test = tester(faces, cells)
    ids = {p: 1 << j for j, p in enumerate(cells)}
    adj = [sum(ids.get(q, 0) for q in neighbours(*p)) for p in cells]
    diagonals = set()
    for p in faces:
        a, b, c, d = map(ids.get, square(*p))
        diagonals.update((a | c, b | d))

    @cache
    def count(J):
        if not J:
            return 1
        a = J & -J
        total = count(J ^ a)
        opts = adj[a.bit_length()-1] & J
        while opts:
            b = opts & -opts
            total += count(J ^ a ^ b)
            opts ^= b
        return total

    # Signed base-16 digits, with one unit step per face.
    assert min(len({p[k] for p in D}) for k in (0, 1)) < 16
    steps = [16**i for i in range(len(faces))]
    seen, parent, weights, twists, jewel = {}, [], [], [], []
    trits = array('I')
    exits, lower, direct = set(), set(), set()
    def root(i):
        while i != parent[i]:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    for h, J, w in socks:
        if test_bends:
            test(h, J, w)
        i = len(parent)
        code = sum(x*s for x, s in zip(h[1:], steps))
        assert code not in seen
        seen[code] = i
        parent.append(i)
        weights.append(count(J))
        twists.append(w)
        jewel.append(J)
        for k, step in enumerate(steps, 1):
            # Enumeration in lexicographic order. Only the lower neighbour
            # can already have been seen.
            j = seen.get(code-step)
            if j is None:
                continue
            big, small = (i, j) if h[k] > 0 else (j, i)
            if J ^ jewel[j] in diagonals:
                assert abs(w - twists[j]) == 1
                if test_z:
                    trits.extend((i, j))
                src = i if abs(w) > abs(twists[j]) else j
                exits.add(src)
                if src == big:
                    direct.add(src)
            else:
                assert w == twists[j]
                parent[root(j)] = root(i)
                lower.add(big)
    sizes = Counter()
    for i, n in enumerate(weights):
        sizes[root(i)] += n
    reached = {root(i) for i in exits}
    stats = Counter(regions=1, tilings=sum(weights), socks=len(parent), comps=len(sizes))
    for i, size in sizes.items():
        if size == 1:
            stats['isolated %d' % twists[i]] += 1
        if twists[i]:
            stats['nonzero'] += 1
            if i not in reached:
                print('F fails', sorted(D), 'twist', twists[i], 'size', size, 'code', next(
                    key for key, j in seen.items() if j == i), flush=True)
                stats['fail'] += 1
    for code, i in seen.items():
        if twists[i] and i not in lower:
            stats['sinks'] += 1
            if i not in direct:
                if not stats['stuck']:
                    print('local obstacle', sorted(D), faces, code, twists[i], i in exits, flush=True)
                stats['stuck'] += 1
    count.cache_clear()
    if test_z:
        report_z(cells, seen, jewel, twists, sizes, root, trits)
    if test_bends:
        print('bend cases', test.counts)
    return stats


def report_z(cells, seen, jewel, twists, sizes, root, trits):
    """Contract flip edges first, then add trit edges in increasing twist windows."""
    best, rep = {}, {}
    for code, i in seen.items():
        c = root(i)
        v = jewel[i].bit_count()
        if v > best.get(c, -1):
            best[c], rep[c] = v, code
    edges = {c: set() for c in sizes}
    pairs = iter(trits)
    for i, j in zip(pairs, pairs):
        c, d = root(i), root(j)
        edges[c].add(d)
        edges[d].add(c)
    zero = {c for c in sizes if twists[c] == 0}
    top = root(seen[0])
    assert top in zero and best[top] == len(cells)
    parent = {c: c for c in sizes}

    def find(c):
        while c != parent[c]:
            parent[c] = parent[parent[c]]
            c = parent[c]
        return c

    window = 0 if len(zero) == 1 else None
    for k in range(1, max(1, max(twists), -min(twists)) + 1):
        for c in sizes:
            if abs(twists[c]) == k:
                for d in edges[c]:
                    if abs(twists[d]) < k:
                        parent[find(c)] = find(d)
        if k == 1:
            groups = {find(c) for c in zero}
            weak = [c for c in zero - {top} if not any(
                find(d) == find(c) and best[d] > best[c] for d in zero)]
        if all(find(c) == find(top) for c in zero):
            if window is None:
                window = k
            break
    fail = [c for c in zero - {top} if not any(
        d in zero and best[d] > best[c] for m in edges[c] for d in edges[m])]
    print('twist range', min(twists), max(twists), 'zero (size, maxV)',
          sorted(((sizes[c], best[c]) for c in zero), reverse=True),
          'Z1 groups', len(groups), 'window', window,
          'Z+ failures', len(fail), 'weak failures', len(weak))
    for c in fail:
        print('Z+ fails: size', sizes[c], 'maxV', best[c], 'code', rep[c])


def canonical(D):
    images = []
    for a, b in ((1, 1), (1, -1), (-1, 1), (-1, -1)):
        X = min(a*x for x, y in D)
        Y = min(b*y for x, y in D)
        points = [(a*x-X, b*y-Y) for x, y in D]
        images.extend((tuple(sorted(points)), tuple(sorted((y, x) for x, y in points))))
    return min(images)


def no_hole(D):
    outer = {(x, y) for x in range(-1, 2+max(x for x, y in D))
             for y in range(-1, 2+max(y for x, y in D))} - D
    todo = [(-1, -1)]
    while todo:
        p = todo.pop()
        if p in outer:
            outer.remove(p)
            todo.extend(neighbours(*p))
    return not outer


def poly(limit, core=False):
    start = 3 if core else 1
    shapes = {tuple((x,y) for x in range(start) for y in range(start))}
    for n in range(start*start, limit+1):
        total = Counter()
        for shape in shapes:
            D = set(shape)
            if no_hole(D):
                total.update(check(D))
        print(n, len(shapes), total, flush=True)
        if n < limit:
            shapes = {canonical(set(P) | {q}) for P in shapes
                      for q in set().union(*(neighbours(*p) for p in P)) - set(P)}


if __name__ == '__main__':
    if sys.argv[1] in ('poly', 'core'):
        poly(int(sys.argv[2]), sys.argv[1] == 'core')
    else:
        from count import count
        a, b = map(int, sys.argv[2:4])
        stats = check({(x, y) for x in range(a) for y in range(b)},
                      '--bends' in sys.argv, '--z' in sys.argv)
        print(a, b, stats)
        assert stats['tilings'] == count(2, min(a, b), max(a, b))
