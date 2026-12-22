"""Components of Q_n(V) (notes/GOODHEIGHT.md) for every V, by listing all tilings cell by cell.  usage: brute.py axbxn"""
import sys
from itertools import combinations
a,b,n=map(int,sys.argv[1].split('x')); s=a*b
def tilings(cells):
    cells=frozenset(cells)
    if not cells: yield frozenset(); return
    p=min(cells)
    for d in range(3):
        q=list(p); q[d]+=1; q=tuple(q)
        if q in cells:
            for t in tilings(cells-{p,q}): yield t|{(p,q)}
def dom(p,q): return (p,q) if p<q else (q,p)
def moves(t):
    part={}
    for p,q in t: part[p]=q; part[q]=p
    out=[]
    # flips
    for p,q in t:
        d=[y-x for x,y in zip(p,q)].index(1)
        for f in range(3):
            if f==d: continue
            p2=list(p); p2[f]+=1; p2=tuple(p2); q2=list(q); q2[f]+=1; q2=tuple(q2)
            if part.get(p2)==q2: out.append(t-{(p,q),(p2,q2)}|{dom(p,p2),dom(q,q2)})
    # trits: 2x2x2 cubes with three pairwise orthogonal dominoes
    seen=set()
    for c in {tuple(x-i for x,i in zip(p,o)) for p in part for o in [(0,0,0),(1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,0,1),(0,1,1),(1,1,1)]}:
        cube=[(c[0]+i,c[1]+j,c[2]+k) for i in(0,1) for j in(0,1) for k in(0,1)]
        ds={dom(p,part[p]) for p in cube if p in part and part[p] in cube}
        if len(ds)!=3: continue
        if len({tuple(y-x for x,y in zip(*e)) for e in ds})!=3: continue
        cl={p for e in ds for p in e}
        for t2 in tilings(cl):
            if t2!=ds and len({tuple(y-x for x,y in zip(*e)) for e in t2})==3 and not (t2&ds): out.append(t-ds|t2)
    return out
res={}
for k in range(s+1):
    for V in combinations(range(s),k):
        cells=[(x,y,z) for x in range(a) for y in range(b) for z in range(n) if not(z==n-1 and x+a*y in V)]
        if len(cells)%2: continue
        ts=set(tilings(cells))
        if not ts: continue
        c=0; left=set(ts)
        while left:
            c+=1; st=[left.pop()]
            while st:
                for u in moves(st.pop()):
                    if u in left: left.remove(u); st.append(u)
        res[V]=c
bad={V:c for V,c in res.items() if c>1}
print(sys.argv[1],'tileable',len(res),'disconnected',len(bad),list(bad.items())[:3])
