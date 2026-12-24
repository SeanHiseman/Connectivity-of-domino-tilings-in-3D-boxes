"""Checks for WIDTH3.md on boxes 3 x b x n, with the twelve rules typed in by hand from the table.  All but 'rules' and 'walk' need python-sat; the solver answers have no stored proofs.
  width3_check.py rules          each rule: same cells before and after, reached by the stated number of flips and trits inside these cells, (Y,X) falls on every floor
  width3_check.py lemma b n      no stuck tiling of 3 x b x n (any top cells missing) violates (T), (F), (C), Lemma 1, Lemma 2 or the bound of Theorem 3
  width3_check.py drop b n i     the same without rule i: is something violated?
  width3_check.py sharp b        is there a stuck tiling with a horizontal domino on floor (b+3)//2?
  width3_check.py walk b n k s   k random tilings (seed s), lowered with the rules only; the highest horizontal domino at the end is compared with the bound"""
import sys, itertools, random
def Y(x,r,f): return ((x,r,f),(x,r+1,f))
def A(r,f): return ((0,r,f),(1,r,f))
def B(r,f): return ((1,r,f),(2,r,f))
def V(x,r,f): return ((x,r,f),(x,r,f+1))
def G(x,u,r,f): return ((min(x,u),r,f),(max(x,u),r,f))                       # rung between columns x and u
# rules, for x=column, u=neighbour column; floor v; written once, reflections are added below.  (name, moves, before, after)
def rules(v):
    R=[('1 double',1,[Y(0,0,v),Y(0,0,v-1)],[V(0,0,v-1),V(0,1,v-1)]),('1 double',1,[A(0,v),A(0,v-1)],[V(0,0,v-1),V(1,0,v-1)]),('1 double',1,[Y(1,0,v),Y(1,0,v-1)],[V(1,0,v-1),V(1,1,v-1)]),
       ('2 parallel',1,[Y(0,0,v),Y(1,0,v)],[A(0,v),A(1,v)]),
       ('4 sink',2,[Y(0,0,v),V(0,0,v-2),V(0,1,v-2)],[Y(0,0,v-2),V(0,0,v-1),V(0,1,v-1)]),('4 sink',2,[Y(1,0,v),V(1,0,v-2),V(1,1,v-2)],[Y(1,0,v-2),V(1,0,v-1),V(1,1,v-1)]),
       ('4 sink',2,[A(0,v),V(0,0,v-2),V(1,0,v-2)],[A(0,v-2),V(0,0,v-1),V(1,0,v-1)])]
    for x,u in ((0,1),(1,0)):
        g=lambda r,f: G(x,u,r,f)
        R+=[('3 trit',1,[Y(x,0,v),g(1,v-1),V(u,0,v-1)],[Y(u,0,v-1),g(0,v),V(x,1,v-1)]),
            ('5 two verticals beside',2,[Y(x,0,v),V(u,0,v-1),V(u,1,v-1)],[Y(u,0,v-1),g(0,v),g(1,v)]),
            ('6 two rungs below',2,[Y(x,0,v),g(0,v-1),g(1,v-1)],[Y(u,0,v-1),V(x,0,v-1),V(x,1,v-1)]),
            ('7 side sink',2,[Y(x,0,v),V(x,0,v-2),g(1,v-1),Y(u,0,v-2)],[g(0,v-2),V(u,1,v-2),V(x,0,v-1),V(x,1,v-1)]),
            ('8 corner sink',3,[Y(x,0,v),V(x,0,v-2),g(1,v-1),V(u,0,v-2)],[g(0,v-2),Y(u,0,v-1),V(x,0,v-1),V(x,1,v-1)]),
            ('12 staircase',5,[Y(x,0,v),V(x,0,v-2),Y(x,1,v-1),g(1,v-2),V(u,1,v-1),V(u,2,v-1)],[Y(x,0,v-2),V(u,1,v-2),g(2,v-1),V(x,0,v-1),V(x,1,v-1),Y(u,1,v)])]
    # 9, 10: v is the floor of the y-domino, the verticals reach floor v+1
    R+=[('9 fork',3,[Y(0,0,v),A(0,v-1),B(1,v-1),V(1,1,v),V(2,1,v)],[Y(1,0,v-1),V(2,1,v-1),V(0,0,v-1),A(1,v),B(1,v+1)]),
        ('10 fork with a vertical',4,[Y(0,0,v),V(1,1,v-1),B(0,v-1),V(1,0,v),V(2,0,v)],[Y(1,0,v-1),V(2,0,v-1),A(0,v),A(1,v),B(0,v+1)]),
        ('11 zigzag',4,[Y(1,0,v),B(0,v-1),A(1,v-1),Y(1,0,v-2),V(0,0,v-2),V(2,1,v-2)],[A(0,v-2),B(1,v-2),Y(0,0,v-1),Y(2,0,v-1),V(1,0,v-1),V(1,1,v-1)])]
    return R
N=lambda D: tuple(sorted(D))
def refl(S,fx,fy):
    return frozenset(N([((2-x if fx else x),(-y if fy else y),z) for x,y,z in d]) for d in S)
def place(b,n):
    """all placements: (name, before, after)"""
    o={}
    for v in range(1,n+1):
        for nm,k,P,Q in rules(v):
            for fx in (0,1):
                for fy in (0,1):
                    P2,Q2=refl(P,fx,fy),refl(Q,fx,fy); ys=[c[1] for d in P2|Q2 for c in d]; zs=[c[2] for d in P2|Q2 for c in d]
                    if min(zs)<1 or max(zs)>n: continue
                    for s in range(-min(ys),b-max(ys)): m=lambda S:frozenset(tuple((x,y+s,z) for x,y,z in d) for d in S); o[m(P2),m(Q2)]=nm
    return o
def cost(T): return (sum(p[2] for p,q in T if p[2]==q[2] and p[0]==q[0]),sum(p[2] for p,q in T if p[2]==q[2] and p[0]!=q[0]))
def nb(T):
    """neighbours by one flip or trit, found from the cells: alternating 4-cycles and 6-cycles in a cube without two opposite corners"""
    m={}
    for p,q in T: m[p]=q; m[q]=p
    o=set(); T=frozenset(T)
    for p,q in T:
        for i in range(3):
            for s in (1,-1):
                sh=lambda c: tuple(c[j]+s*(j==i) for j in range(3))
                if m.get(sh(p))==sh(q): o.add(T-{(p,q),N((sh(p),sh(q)))}|{N((p,sh(p))),N((q,sh(q)))})
    for c in {tuple(c[i]-e[i] for i in range(3)) for c in m for e in itertools.product((0,1),repeat=3)}:
        cu=[tuple(c[i]+e[i] for i in range(3)) for e in itertools.product((0,1),repeat=3)]; ins=[N((x,m[x])) for x in cu if x in m and m[x] in cu and x<m[x]]
        for t in itertools.combinations(ins,3):
            if len({[i for i in range(3) if p[i]!=q[i]][0] for p,q in t})<3: continue
            U={x for d in t for x in d}; miss=[x for x in cu if x not in U]
            if len(U)!=6 or any(miss[0][i]==miss[1][i] for i in range(3)): continue
            E=[N((x,y)) for x,y in itertools.combinations(U,2) if sum(abs(a-b) for a,b in zip(x,y))==1]; o.add(T-set(t)|{e for e in E if e not in t})
    return o
def test_rules():
    ok=True
    for v in (5,6):
        for nm,k,P,Q in rules(v):
            P,Q=frozenset(map(N,P)),frozenset(map(N,Q)); same=sorted(c for d in P for c in d)==sorted(c for d in Q for c in d); lay={P}; seen={P}; s=0
            while Q not in seen and s<8: s+=1; lay={u for t in lay for u in nb(t)}-seen; seen|=lay
            dn=[sum(1 for p,q in S if p[2]==q[2] and (p[0]==q[0])==y) for S in (Q,P) for y in (True,False)]; d=[a-b for a,b in zip(cost(Q),cost(P))]; dY=dn[0]-dn[2]; dX=dn[1]-dn[3]
            # shift to floor v0: changes are linear in the shift; test on the lowest floor possible and as a slope
            low=min(c[2] for x in P for c in x)-1; f=lambda j:(d[0]+j*dY,d[1]+j*dX); good=same and s==k and all(f(j)<(0,0) for j in range(-low,200)); ok&=good
            if v==5: print(f'  {nm:26s} {s} moves, change of (Y,X) at floor {v}: {tuple(d)}, {"ok" if good else "WRONG"}')
    print('rules:',ok)
def encode(b,n,skip=None):
    cells=[(x,y,z) for x in range(3) for y in range(b) for z in range(1,n+1)]; C=set(cells); num={}
    for c in cells:
        for i in range(3):
            q=tuple(c[j]+(j==i) for j in range(3))
            if q in C: num[c,q]=len(num)+1
    at={c:[] for c in cells}
    for (p,q),k in num.items(): at[p].append(k); at[q].append(k)
    cl=[at[c] for c in cells if c[2]<n]+[[-i,-j] for c in cells for i,j in itertools.combinations(at[c],2)]
    for (P,Q),nm in place(b,n).items():
        if skip is None or int(nm.split()[0])!=skip: cl.append([-num[d] for d in P])
    return num,cl
def bad(b,n,num,only=None):
    """clause sets, one literal list per violated statement: list of (name, conjunction of literals) ; literals: domino numbers, negative = absent"""
    g=lambda d: num.get(N(d)); o=[]
    def full(d,z):
        """conjunctions of dominoes, one must hold"""
        (x,r,_),(u,_,_)=d
        if z==1: return [[]]
        return [[Y(x,r-1,z-1),Y(x,r+1,z-1)]] if x==u else [[Y(x,r-1,z-1),Y(u,r,z-1)],[Y(x,r,z-1),Y(u,r-1,z-1)]]
    def forb(nm,L):
        L=[g(d) for d in L]
        if None not in L: o.append((nm,L))
    def need(nm,L,alts):
        """L present => one alternative (list of dominoes) present"""
        L=[g(d) for d in L]
        if None in L: return
        al=[[g(d) for d in a] for a in alts]; al=[a for a in al if None not in a]
        if any(not a for a in al): return
        for pick in itertools.product(*al): o.append((nm,L+[-p for p in pick]))
    for z in range(2,n+1):
        for r in range(b):
            for x in range(3):                                               # y-dominoes
                e=Y(x,r,z)
                if g(e) is None: continue
                if x!=1:
                    R=lambda s,f:(A if x==0 else B)(s,f); O=lambda s,f:(B if x==0 else A)(s,f); kids=[[Y(x,r-1,z-1),Y(x,r+1,z-1)],[R(r,z-1),Y(x,r+1,z-1)],[Y(x,r-1,z-1),R(r+1,z-1)]]
                    if z<n:                                                   # Lemma 1, below the top floor
                        for s,t in ((0,1),(1,0)):
                            H=[e,R(r+s,z-1),Y(x,r+1 if t else r-1,z-1)]; need('Lemma 1a',H,[[O(r+t,z-1)]]); need('Lemma 1b',H,[[V(1,r+t,z)]]); need('Lemma 1c',H,[[Y(2-x,r,z)]]); need('Lemma 1d',H,[[V(1,r+s,z)],[Y(1,r-1 if t else r+1,z)]])
                else: kids=[[Y(1,r-1,z-1),Y(1,r+1,z-1)],[A(r,z-1),B(r+1,z-1)],[B(r,z-1),A(r+1,z-1)]]
                need('T',[e],kids)
                for k in kids:
                    for d in k: need('F',[e]+k,full(d,z-1))
                for u in ((1,) if x!=1 else (0,2)):
                    for s in (r,r+1):
                        if z>2: forb('C',[e,V(u,s,z-2)])
                        if z<n: forb('Lemma 2',[e,V(u,s,z-1)])
            for e,out,st in ((A(r,z),0,B(r,z-1)),(B(r,z),2,A(r,z-1))):        # rungs
                kids=[[Y(out,r-1,z-1),Y(1,r,z-1)],[Y(out,r,z-1),Y(1,r-1,z-1)],[st]]; need('T',[e],kids)
                for k in kids:
                    for d in k: need('F',[e]+k,full(d,z-1))
                for d in (Y(out,r-1,z-1),Y(out,r,z-1)): need('F',[e,st,d],full(d,z-1))
    for (p,q),k in num.items():
        if p[2]==q[2]>(b+3)//2: o.append(('height',[k]))
    return [t for t in o if only is None or t[0]==only]
def solve(b,n,skip=None,only=None):
    from pysat.solvers import Solver
    num,cl=encode(b,n,skip); X=bad(b,n,num,only); m=len(num); s=Solver(name='maplechrono',bootstrap_with=cl); s.add_clause([m+1+i for i in range(len(X))])
    for i,(nm,L) in enumerate(X):
        for l in L: s.add_clause([-(m+1+i),l])
    r=s.solve(); return (r,sorted({X[v-m-1][0] for v in s.get_model() if v>m and v<=m+len(X)}) if r else [],len(X))
def walk(b,n,k,seed):
    random.seed(seed); pl=place(b,n); by={}
    for (P,Q),nm in pl.items(): by.setdefault(min(P),[]).append((P,Q,nm))
    from collections import Counter; used=Counter(); hi=0; steps=0
    for _ in range(k):
        T=None
        while T is None:                                                      # random tiling: greedy from below, top cells free
            T=set(); occ=set(); ok=True
            for z in range(1,n+1):
                L=[(x,y,z) for x in range(3) for y in range(b) if (x,y,z) not in occ]; random.shuffle(L)
                for c in L:
                    if c in occ: continue
                    N4=[d for d in ((c[0]+1,c[1],z),(c[0]-1,c[1],z),(c[0],c[1]+1,z),(c[0],c[1]-1,z)) if 0<=d[0]<3 and 0<=d[1]<b and d not in occ]
                    if N4 and random.random()<.75: d=random.choice(N4)
                    elif z<n: d=(c[0],c[1],z+1)
                    else: continue
                    occ|={c,d}; T.add(N((c,d)))
        while True:
            c=[(P,Q,nm) for d in T for P,Q,nm in by.get(d,()) if P<=T]
            if not c: break
            P,Q,nm=random.choice(c); c0=cost(T); T=T-P|Q; assert cost(T)<c0; used[nm.split()[0]]+=1; steps+=1
        hi=max([hi]+[p[2] for p,q in T if p[2]==q[2]]); assert hi<=(b+3)//2
    print(f'  3x{b}x{n}: {k} random tilings lowered in {steps} rule steps, highest horizontal domino at the end: floor {hi} (bound {(b+3)//2}); rule uses {dict(sorted(used.items(),key=lambda t:int(t[0])))}',flush=True)
if __name__=='__main__':
    c=sys.argv[1]; a=list(map(int,sys.argv[2:]))
    if c=='rules': test_rules()
    if c=='lemma': r,w,m=solve(*a); print(f'  3x{a[0]}x{a[1]}: '+('VIOLATED '+str(w) if r else f'no stuck tiling violates any of {m} statements'),flush=True)
    if c=='drop': r,w,m=solve(a[0],a[1],a[2]); print(f'  3x{a[0]}x{a[1]} without rule {a[2]}: '+('fails: '+str(w) if r else 'still holds'),flush=True)
    if c=='sharp':
        from pysat.solvers import Solver
        b=a[0]; h=(b+3)//2; num,cl=encode(b,h); s=Solver(name='maplechrono',bootstrap_with=cl+[[k for (p,q),k in num.items() if p[2]==q[2]==h]]); print(f'  3x{b}: stuck tiling with a horizontal domino on floor {h}: {s.solve()}',flush=True)
    if c=='walk': walk(*a)
