"""Standalone verification. Python standard library, no project imports.
Read two lists of dominoes and check both (X) and the actual move obstruction.
The direct move test uses no layer matroid or proposed cut.
"""
import json
from itertools import product
from pathlib import Path


def neighbors(x):
    for i in range(3):
        for delta in (-1,1):
            yield x[:i]+(x[i]+delta,)+x[i+1:]


def perfect(region):
    """Bipartite matching by shortest augmenting paths. On failure verify Hall."""
    mate = {}
    for root in sorted(x for x in region if sum(x)%2==0):
        parent = {}
        todo = [root]
        for x in todo:
            for y in neighbors(x):
                if y not in region or y in parent:
                    continue
                parent[y] = x
                if y not in mate:
                    while True:
                        x = parent[y]
                        old = mate.get(x)
                        mate[y],mate[x] = x,y
                        if x==root:
                            break
                        y = old
                    break
                todo.append(mate[y])
            else:
                continue
            break
        else:
            N = {y for x in todo for y in neighbors(x) if y in region}
            assert len(N)<len(set(todo))
            return False
    assert set(mate)==region and all(mate[y]==x and x in neighbors(y) for x,y in mate.items())
    return True


def patterns(p):
    # All alternating 4- and 6-cycles through p within coordinate span one.
    def extend(path):
        if len(path) in (4,6) and p in neighbors(path[-1]):
            if path[1]<path[-1]:
                yield path
        if len(path)<6:
            for y in neighbors(path[-1]):
                if y not in path and all(max(a)-min(a)<=1 for a in zip(*path,y)):
                    yield from extend(path+[y])
    yield from extend([p])


def verify():
    if not __debug__:
        raise SystemExit('Run without -O so that all checks are enabled.')
    one,two = json.loads(Path('logs/pair24.json').read_text(encoding='ascii'))
    p = (1,21,2)
    q = (2,20,2)
    b = (1,21,1)
    a = (2,20,1)
    d = (1,20,2)
    box = set(product(range(26),repeat=3))
    prefix = {x for x in box if sum(x)<24}
    L = {x for x in prefix if sum(x)==23}
    C = {tuple(x) for e in one for x in e if sum(x)==24}
    R = prefix|C
    assert C<=box
    X = {x for x in box if sum(x)==24 and 2<=x[2]<20 and min(x[:2])<3}
    E = {(i,24-i,0) for i in range(24)} | {(i,23-i,1) for i in range(23) if i not in (1,2)}
    assert C==X|E|{(17,3,4),(17,4,3),(18,3,3)}
    def check(tiles):
        mate = {}
        for u,v in tiles:
            x,y = tuple(u),tuple(v)
            assert x not in mate and y not in mate and y in neighbors(x)
            mate[x],mate[y] = y,x
        assert set(mate)==R
        return {x:mate[x] for x in C}
    A,B = check(one),check(two)
    assert {x for x in C if A[x]!=B[x]}=={p,q}
    assert (A[q],A[p],B[q],B[p])==(a,d,d,b)
    print('certificate OK. Region',len(R),'top layer',len(C),'tilings',len(one),len(two))
    print('two-cell path',a,q,d,p,b)
    # Independently solve both constrained tiling problems from scratch.
    for pair in ((a,d),(d,b)):
        assert perfect(R-{p,q,*pair})
        print('fresh matching with prescribed partners',pair,'OK')

    # Check the two disjoint capacity bounds for arbitrary states of (X).
    O = {v for v in L if v[2]<2}
    row = {x for x in R if sum(x)==22 and x[2]==0}
    touch = lambda S: {v for x in S for v in neighbors(x) if v in R}
    assert len(touch(row)-O)<len(row)
    low = {c for c in C if c[2]<2}
    assert touch(low)<=O
    group = X
    assert p in group and not group & low
    lower = len(group)-len(touch(group)-O)
    upper = len(O)-len(low)-(len(row)-len(touch(row)-O))
    assert lower==upper==1
    print('group',len(group),'inside neighbors',len(touch(group)-O),
          'outside capacity',len(O),'reserved',len(low),'row',len(row),
          'upper neighbors',len(touch(row)-O),'forced exits',lower)
    # Also check the proposed intermediate state by a fresh matching.
    holes = L-(set(A.values())|set(B.values()))
    S = {x for x in L-O if min(x[:2])>=3 or x[2]>=20}
    assert holes==S-{(17,3,3),(17,4,2),(18,3,2)}
    assert not perfect((prefix-L)|holes|{d})
    assert holes.isdisjoint(O) and len(holes)==143
    # The row bound forbids every extension within L-O. Check that
    # every other one-element extension is a basis.
    assert all(perfect((prefix-L)|holes|{x}) for x in O)
    print('intermediate hole set fails Hall. H0',len(holes),'closure',len(L-O),
          'independent outside extensions',len(O))
    for x in (p,q):
        m, = (set(neighbors(x)) & L)-{A[x],B[x]}
        print('third neighbor of',x,'is',m,'covered by',next(c for c in C if A[c]==m))

    tests = 0
    for cycle in patterns(p):
        if b not in (cycle[1],cycle[-1]) or not R.issuperset(cycle):
            continue
        # The two omitted cube corners must be opposite for a trit.
        # Equivalently each coordinate occurs three times at each value.
        if len(cycle)==6 and any(sum(a)-6*min(a)!=3 for a in zip(*cycle)):
            continue
        assert len(C.intersection(cycle))==1  # no adjacency hexagon
        assert not perfect(R-set(cycle))
        tests += 1
        print('residual Hall obstruction',cycle)
    assert tests==4
    print('all',tests,'candidate move supports excluded. Disconnected for (X) and for flips/trits.')


if __name__=='__main__':
    verify()
