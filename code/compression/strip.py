"""Regions a x b x n with their dominoes, all composites of at most `depth` flips and trits (each move uses a domino made by the one before),
and the six rules of the strip theorem in COMPRESSION.md.  Used by strip_lemma.py and strip_global.py."""
import itertools
from collections import defaultdict
class Base:
    def __init__(s,a,b,n,depth):
        s.a,s.b,s.n=a,b,n; s.cells=cells=list(itertools.product(range(a),range(b),range(n))); C=set(cells); s.num=num={}
        for c in cells:
            for i in range(3):
                d=tuple(c[j]+(i==j) for j in range(3))
                if d in C: num[c,d]=len(num)+1
        s.dom=dom={v:k for k,v in num.items()}; E=lambda p,q: num[min(p,q),max(p,q)]; mv=set()
        def cyc(q):
            D=[E(q[i],q[(i+1)%len(q)]) for i in range(len(q))]; A,B=frozenset(D[::2]),frozenset(D[1::2]); mv.update({(A,B),(B,A)})
        for c in cells:
            e=lambda *t: tuple(c[m]+(m in t) for m in range(3))
            for i,j in itertools.combinations(range(3),2):
                if e(i,j) in C: cyc([c,e(i),e(i,j),e(j)])                     # flips
            if e(0,1,2) in C:                                                 # trits: hexagons missing two opposite corners
                cube=[tuple(c[m]+o[m] for m in range(3)) for o in itertools.product((0,1),repeat=3)]
                for r in range(4):
                    rest=[x for m,x in enumerate(cube) if m not in (r,7-r)]; q=[rest[0]]
                    while len(q)<6: q.append(next(x for x in rest if x not in q and sum(abs(g-h) for g,h in zip(x,q[-1]))==1))
                    cyc(q)
        by=defaultdict(list)
        for A,B in mv:
            for v in A: by[v].append((A,B))
        free=lambda X: len({p for v in X for p in dom[v]})==2*len(X)
        layer=set(mv); s.comp=set(mv)
        for _ in range(depth-1):
            new=set()
            for A,B in layer:
                for v in B:
                    for P,Q in by[v]:
                        need=P-B; X=(A|need,(B-P)|Q)
                        if not need&A and X[0]!=X[1] and X not in s.comp and free(X[0]): new.add(X)
            layer=new; s.comp|=new
        s.hor={v for v,(p,q) in dom.items() if p[2]==q[2]}
def six(B):
    """the six rules, numbered as in COMPRESSION.md (floors count from 0 here)"""
    N,b,n=B.num,B.b,B.n; X=lambda y,z:N[(0,y,z),(1,y,z)]; Y=lambda x,y,z:N[(x,y,z),(x,y+1,z)]; V=lambda x,y,z:N[(x,y,z),(x,y,z+1)]; o=[]; f=frozenset
    for z in range(n):
        for y in range(b):
            for e,g in [(lambda k,y=y:X(y,k),((0,y),(1,y)))]+([(lambda k,x=x,y=y:Y(x,y,k),((x,y),(x,y+1))) for x in (0,1)] if y+1<b else []):
                if z>=1: o.append((f([e(z),e(z-1)]),f([V(*p,z-1) for p in g])))                                   # 1 double
                if z>=2: o.append((f([e(z)]+[V(*p,z-2) for p in g]),f([e(z-2)]+[V(*p,z-1) for p in g])))          # 2 sink
            if y+1<b:
                o.append((f([Y(0,y,z),Y(1,y,z)]),f([X(y,z),X(y+1,z)])))                                           # 3 two parallel y-dominoes
                if z>=1:
                    for x in (0,1):
                        for p,q in ((y,y+1),(y+1,y)):
                            o.append((f([Y(x,y,z),X(p,z-1),V(1-x,q,z-1)]),f([X(q,z),Y(1-x,y,z-1),V(x,p,z-1)])))   # 4 trit
                        o.append((f([Y(x,y,z),X(y,z-1),X(y+1,z-1)]),f([Y(1-x,y,z-1),V(x,y,z-1),V(x,y+1,z-1)])))  # 5 y-domino over two x-dominoes
                        o.append((f([Y(x,y,z),V(1-x,y,z-1),V(1-x,y+1,z-1)]),f([Y(1-x,y,z-1),X(y,z),X(y+1,z)])))  # 6 y-domino beside two verticals
    for A,C in o: assert sorted(p for v in A for p in B.dom[v])==sorted(p for v in C for p in B.dom[v])
    return o
