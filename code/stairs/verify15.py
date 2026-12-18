"""Independent enumeration and full-tiling replay for the smaller example."""
from itertools import product, combinations
from pathlib import Path
import json
from verify24 import neighbors, perfect
from verify_extension24 import matching, plus, step
from verify_bridges24 import link


def states(R,C):
    # No strip counts. Prune only when a partial matching cannot be completed.
    adj = {x:R.intersection(neighbors(x)) for x in C}
    def visit(V,left,M):
        if not left:
            if perfect(V):
                yield M
            return
        x = min(left,key=lambda v:(len(adj[v]&V),v))
        options = sorted(adj[x]&V)
        for v in options:
            rest = V-{x,v}
            if len(options)==1 or perfect(rest):
                yield from visit(rest,left-{x},M|{x:v})
    return list(visit(R,C,{}))


def components(R,states):
    # Check a spanning forest by actual links and rule out every other
    # connection even under the larger adjacency relation (X).
    parts = [{i} for i in range(len(states))]
    for i,j in combinations(range(len(states)),2):
        if parts[i] is parts[j]:
            continue
        M,N = states[i],states[j]
        diff = [x for x in M if M[x]!=N[x]]
        if len(diff)==1 or (len(diff)==3 and {M[x] for x in diff}=={N[x] for x in diff}):
            assert link(R,M,N)
            both = parts[i]|parts[j]
            for k in both:
                parts[k] = both
    return sorted(len(s) for i,s in enumerate(parts) if min(s)==i)


def verify():
    read = lambda name: json.loads(Path('logs',name+'.json').read_text())
    A,B = map(matching,read('pair15'))
    box = set(product(range(16),repeat=3))
    C = {(i,j,k) for i,j,k in box if i+j+k==15 and (
        (k==0 and j>0) or (k==1 and i>=2 and j>0) or
        (2<=k<=13 and (i<2 or j==0)) or (i,j,k)==(12,1,2))}
    R = C|{x for x in box if sum(x)<15}
    assert set(A)==set(B)==R
    assert {x for x in C if A[x]!=B[x]}=={(0,13,2),(1,12,2)}
    assert sum(A[x]!=B[x] for x in R)==8
    print('region',len(R),'top',len(C),'dominoes',len(A)//2,'different cells',8)
    S = states(R,C)
    sizes = components(R,S)
    print('states',len(S),'components for links and (X)',sizes)
    assert sizes==[1,1,156]
    r = (2,11,2)
    paths = read('repairs24')
    assert len(paths)==3 and {x for x in neighbors(r) if x not in R}=={plus(r,i) for i in (1,2,3)}
    for i,path in enumerate(paths,1):
        v = plus(r,i)
        assert perfect(box-R-{r,v})
        T = A|{r:v,v:r}
        for move in path:
            step(T,[[(x-1,y-8,z) for x,y,z in edge] for edge in move])
        assert T==B|{r:v,v:r}
        print('partner',v,'moves',len(path),'flips',sum(len(m)==2 for m in path),
              'trits',sum(len(m)==3 for m in path),'exterior feasible, isolated replay OK')


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Use assertions.')
    verify()
