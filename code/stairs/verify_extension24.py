"""Replay the extension and repair certificates. No project imports."""
from itertools import product
from pathlib import Path
import json


def matching(edges):
    mate = {}
    for a,b in edges:
        u,v = tuple(a),tuple(b)
        assert len(u)==len(v)==3 and all(type(n)==int for n in u+v)
        assert sum(abs(x-y) for x,y in zip(u,v))==1
        assert u not in mate and v not in mate
        mate[u],mate[v] = v,u
    return mate


def step(T,edges):
    """A step lists the new dominoes on its support."""
    new = matching(edges)
    assert len(new) in (4,6)
    assert all(x in T and T[x] in new and T[x]!=new[x] for x in new)
    axes = [sorted(set(col)) for col in zip(*new)]
    assert all(a[-1]-a[0]<=1 for a in axes)
    omitted = set(product(*axes))-new.keys()
    if len(new)==4:
        assert not omitted
    else:
        u,v = omitted
        assert all(x!=y for x,y in zip(u,v))
    T.update(new)


def plus(x,i):
    return tuple(n+(k==i) for k,n in enumerate(x,1))


def verify():
    if not __debug__:
        raise SystemExit('Use Python with assertions enabled.')
    read = lambda file: json.loads(Path('logs',file+'.json').read_text())
    A,B = map(matching,read('pair24'))
    ext = read('extension24')
    W = matching(ext['exterior'])
    inside = read('inside24')
    R = set(A)
    dims = tuple(max(c)+1 for c in zip(*R))
    assert set(B)==R and dims==(24,25,24)
    assert set(W)==set(product(*map(range,dims)))-R
    print('box',dims,'region',len(R),'exterior',len(W),'total dominoes',(len(R)+len(W))//2)

    p,b = (1,21,2),(1,21,1)
    z,h = (2,21,1),(1,22,1)
    assert A[p]!=b and B[p]==b
    # Compare components of the symmetric difference.
    left = {x for x in R if A[x]!=B[x]}
    lengths = []
    while left:
        v = min(left)
        cycle = set()
        while v not in cycle:
            cycle.add(v)
            v = (A if len(cycle)%2 else B)[v]
        left -= cycle
        lengths.append(len(cycle))
        if p in cycle:
            core = cycle
    print('alternating cycle sizes',sorted(lengths))
    assert len(core)==8
    support = {tuple(x) for m in ext['repairs']['3'] for e in m for x in e}
    assert support==core|{z,plus(z,3)}
    # Check the interior walk once in isolation, leaving the core untouched.
    T = {x:A[x] for x in R-core}
    for m in inside:
        step(T,m)
    assert T=={x:B[x] for x in R-core}
    print('interior steps',len(inside),'flips',sum(len(m)==2 for m in inside),
          'trits',sum(len(m)==3 for m in inside))

    # At level 24 all lower neighbors are in R. Check all feasible upward
    # choices, including the unique pair that cannot be used simultaneously.
    assert z in W and h in W
    assert all(plus(x,i) in W for x in (z,h) for i in (1,2,3))
    assert all(tuple(a-(i==k) for k,a in enumerate(x)) in R for x in (z,h) for i in range(3))
    count = 0
    for i,j in product((1,2,3),repeat=2):
        a,c = plus(z,i),plus(h,j)
        if a==c:
            continue
        count += 1
        # Make this exterior by flips from W.
        U = W.copy()
        for x,y in ((z,a),(h,c)):
            if U[x]!=y:
                step(U,[(x,y),(U[x],U[y])])
        assert U[z]==a and U[h]==c
        label = str(i)+str(j)
        if label=='13':
            # This flip removes p-b regardless of any other exterior edges.
            T = B|{h:c,c:h}
            step(T,[(b,h),(p,c)])
            assert T[p]!=b
            # One exterior flip permits repair 3 for parallel stacked pairs.
            w = plus(z,3)
            assert U[w]==plus(a,3)
            seq = [[(z,w),(a,U[w])]]+ext['repairs']['3']+[[(z,a),(w,U[w])]]
            fixed = {z:a,a:z,w:U[w],U[w]:w}
        else:
            seq = ext['repairs'][label if i==1 else str(i)]
            fixed = {z:a,a:z}
            if i==1:
                fixed.update({h:c,c:h})
        # Verify with the rest of the exterior completely absent.
        T = A|fixed
        for m in seq:
            step(T,m)
        assert T=={x:(B if x in core else A)[x] for x in R}|fixed
        T = A|U
        walk = seq+inside
        for m in walk:
            step(T,m)
        assert T==B|U
        print(label,'local',len(seq),'walk',len(walk),'flips',sum(len(m)==2 for m in walk),
              'trits',sum(len(m)==3 for m in walk))
    assert count==8
    print('All eight representative extensions joined by the earlier walks.')

    # Exhaust all partners at a different missing cell. First replay each
    # walk with its single helper and no other exterior cells present.
    r = (3,19,2)
    routes = read('repairs24')
    assert len(routes)==3 and r in W
    assert all(tuple(a-(i==k) for k,a in enumerate(r)) in R for i in range(3))
    for i,seq in enumerate(routes,1):
        y = plus(r,i)
        assert y in W
        fixed = {r:y,y:r}
        assert {tuple(x) for m in seq for e in m for x in e}-R==set(fixed)
        T = A|fixed
        for m in seq:
            step(T,m)
        assert T=={x:(B if x in core else A)[x] for x in R}|fixed
        for m in inside:
            step(T,m)
        assert T==B|fixed

        # Also realize each choice in a full box of type 13 without the
        # extra parallel domino used in the earlier six-step repair.
        U = W.copy()
        for x,v in [(z,(3,21,1)),((3,22,1),(3,22,2)),
                    ((2,22,1),(3,22,1)),((2,21,2),(2,22,2)),(r,y)]:
            if U[x]!=v:
                step(U,[(x,v),(U[x],U[v])])
        assert U[z]==plus(z,1) and U[h]==plus(h,3) and U[r]==y
        assert U[2,21,2]!=(3,21,2)
        T = A|U
        walk = seq+inside
        for m in walk:
            step(T,m)
        assert T==B|U
        print('helper',r,y,'local',len(seq),'walk',len(walk),
              'flips',sum(len(m)==2 for m in walk),'trits',sum(len(m)==3 for m in walk),
              'isolated and in type 13 without parallel domino')
    print('All possible partners of the single exterior helper checked.')


if __name__=='__main__':
    verify()
