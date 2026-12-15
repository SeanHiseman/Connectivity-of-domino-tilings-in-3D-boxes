"""Enumerate two-floor exceptions, their minimum representatives and escape flips."""
from collections import Counter
from functools import cache
from pathlib import Path
import sys
from boundaries import orbit


def analyze(w, l, report):
    n = w*l
    nb = [set() for _ in range(2*n)]
    for i in range(2*n):
        for j in (i+1, i+w, i+n):
            if (j < 2*n and (j != i+1 or j % w)
                    and (j != i+w or i//n == j//n)):
                nb[i].add(j)
                nb[j].add(i)

    # Allowed cycles. Chorded hexagons are redundant.
    changes = set()

    def visit(path):
        v = path[-1]
        if len(path) in (4, 6) and path[0] in nb[v]:
            if all(len(nb[u].intersection(path)) == 2 for u in path):
                edges = [tuple(sorted(e)) for e in zip(path, path[1:]+path[:1])]
                changes.add((frozenset(edges[::2]), frozenset(edges[1::2])))
            return
        if len(path) < 6:
            for x in nb[v]:
                if x > path[0] and x not in path:
                    visit(path+[x])

    for i in range(2*n):
        visit([i])

    @cache
    def matchings(free):
        if not free:
            return [frozenset()]
        i = min(free)
        return [m | {(i,j)} for j in nb[i] & free
                for m in matchings(free - {i,j})]

    def vertical(t):
        return tuple(sorted(i for i,j in t if j-i == n))

    def key(t):
        return len(vertical(t)), sorted(t)

    records = {}
    for line in Path(report).read_text().splitlines():
        if line.startswith('repeat'):
            _, height, mask, size = line.split()
            assert height == '2'
            records.setdefault(int(mask), []).append(int(size))
    print('mask\tsize\tvertical\tbottom\tupper\tescape')
    counts = Counter()
    for s in sorted(records):
        group = orbit(s,w,l)
        if (w,l)==(4,5):
            # Put the missing outside column on the left and the four
            # consecutive present sites in the next column at its lower indices.
            normal, = (m for m in group if (m&0x11111)==0x11111 and (m&0x2222)==0)
            assert len(group)==4
        else:
            normal=min(group)
        if s != normal:
            continue
        assert all(records[t] == records[s] for t in group)
        tiles = frozenset(i for i in range(n) if s >> i & 1)
        top = frozenset(range(n)) - tiles
        assert len(matchings(top)) == 1
        escape = min(map(sorted,matchings(tiles)))
        missing = {i+n for i in tiles}
        free = frozenset(range(2*n)) - missing
        moves = [(a,b) for a,b in changes if all(i in free and j in free for i,j in a)]
        remaining = set(matchings(free))
        bad = []
        while remaining:
            comp = [remaining.pop()]
            for t in comp:
                for a,b in moves:
                    if a <= t:
                        u = (t-a) | b
                        if u in remaining:
                            remaining.remove(u)
                            comp.append(u)
            if not all(vertical(t) for t in comp):
                continue
            bad.append(len(comp))
            t = min(comp, key=key)
            low = sorted(e for e in t if e[1] < n)
            high = sorted((i-n,j-n) for i,j in t if i >= n)
            if (w,l)==(4,5):
                assert vertical(t)==(1,13) and (5,9) in high
                assert low==[(0,4),(2,3),(5,6),(7,11),(8,9),(10,14),(12,16),(15,19),(17,18)]
                assert all({(1,21),(13,33),(25,29)} <= u for u in comp)
            print(s,len(comp),vertical(t),low,high,escape,sep='\t')
            counts[len(comp),len(set(map(vertical,comp))),
                   len({tuple(sorted(e for e in u if e[1]<n)) for u in comp}),
                   len({tuple(sorted(e for e in u if e[0]>=n)) for u in comp})] += len(group)
        assert sorted(bad) == sorted(records[s])
        matchings.cache_clear()
    print('counts by size, distinct vertical sets, bottom and top patterns', counts, file=sys.stderr)


if __name__ == '__main__':
    analyze(int(sys.argv[1]),int(sys.argv[2]),sys.argv[3])
