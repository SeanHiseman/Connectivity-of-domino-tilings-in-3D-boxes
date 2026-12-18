"""Check the projected link test against every tiling in small boxes."""
from itertools import combinations, product
from pathlib import Path
from verify_bridges24 import link


def tiles(V):
    if not V:
        yield {}
        return
    a = min(V)
    for i in range(3):
        b = tuple(u+(j==i) for j,u in enumerate(a))
        if b in V:
            for T in tiles(V-{a,b}):
                yield T|{a:b,b:a}


def single(A,B):
    D = {x for x in A if A[x]!=B[x]}
    if len(D) not in (4,6):
        return False
    axes = list(zip(*D))
    if any(max(t)-min(t)>1 for t in axes):
        return False
    return len(D)==4 or all(t.count(min(t))==3 for t in axes)


def test(dims):
    box = set(product(*map(range,dims)))
    full = list(tiles(box))
    regions = set()
    for T in full:
        for t in range(1,sum(dims)-2):
            R = frozenset(x for x in box if sum(x)<t or sum(x)==t and sum(T[x])<t)
            regions.add((t,R))
            for x in box-R:
                if sum(x)==t:
                    regions.add((t,R|{x,T[x]}))
    pairs = edges = borrowed = 0
    for t,R in regions:
        borrowed += any(sum(x)>t for x in R)
        top = sorted(x for x in R if sum(x)==t)
        groups = {}
        for T in full:
            if all(T[x] in R for x in R):
                groups.setdefault(tuple(T[x] for x in top),[]).append({x:T[x] for x in R})
        graph = {a:set() for a in groups}
        for a,b in combinations(groups,2):
            pairs += 1
            actual = any(single(U,V) for U in groups[a] for V in groups[b])
            found = link(R,dict(zip(top,a)),dict(zip(top,b))) is not None
            assert found==actual
            if actual:
                graph[a].add(b)
                graph[b].add(a)
                edges += 1
        seen = {next(iter(groups))}
        queue = list(seen)
        for a in queue:
            queue.extend(graph[a]-seen)
            seen.update(graph[a])
        assert seen==groups.keys()
    return (f'box {dims} tilings {len(full)} regions {len(regions)} including enlarged {borrowed} '
            f'state pairs {pairs} links {edges} OK')


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Use assertions.')
    results = [test(d) for d in [(2,2,2),(2,2,3),(2,3,3)]]
    print(*results,sep='\n')
    Path('logs/test_bridges.txt').write_text('\n'.join(results)+'\n')
