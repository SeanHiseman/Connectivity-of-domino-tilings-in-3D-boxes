"""All tilings one flip or trit away.  A tiling is a set of dominoes ((x,y,z),(x2,y2,z2)).  Moves are found by retiling 2x2x2 cubes literally: the
dominoes inside a cube are replaced by another tiling of the same cells that changes 2 parallel or 3 mutually perpendicular dominoes."""
import itertools
from functools import lru_cache
CUBE=list(itertools.product((0,1),repeat=3))
@lru_cache(None)
def tl(cs):
    if not cs: return (frozenset(),)
    p=min(cs); o=[]
    for i in range(3):
        q=tuple(p[j]+(i==j) for j in range(3))
        if q in cs: o+=[t|{(p,q)} for t in tl(cs-{p,q})]
    return tuple(o)
@lru_cache(None)
def swaps(ds):
    cs=frozenset(c for d in ds for c in d); out=[]
    ax=lambda d:[x!=y for x,y in zip(*d)].index(True)
    for t in tl(cs):
        A,B=ds-t,t-ds
        if len(A)==2 and len({ax(d) for d in A})==1 and len({ax(d) for d in B})==1 and len({c for d in A for c in d})==4: out.append((A,B))
        if len(A)==3 and len({ax(d) for d in A})==3 and len({ax(d) for d in B})==3: out.append((A,B))
    return tuple(out)
def nbrs(T):
    done=set()
    for d in T:
        for o in itertools.product((-1,0),repeat=3):
            c=tuple(i+j for i,j in zip(d[0],o))
            if c in done: continue
            done.add(c); In=[]
            for q in CUBE:
                p=tuple(i+j for i,j in zip(c,q))
                for i in range(3):
                    if q[i]==0:
                        r=tuple(p[j]+(i==j) for j in range(3))
                        if (p,r) in T: In.append((tuple(q),tuple(r[j]-c[j] for j in range(3))))
            if len(In)<2: continue
            sh=lambda D: frozenset((tuple(i+j for i,j in zip(p,c)),tuple(i+j for i,j in zip(r,c))) for p,r in D)
            for A,B in swaps(frozenset(In)): yield (T-sh(A))|sh(B)
