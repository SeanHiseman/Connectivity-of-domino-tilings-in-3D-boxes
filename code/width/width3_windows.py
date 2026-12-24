"""The Cone Lemma of WIDTH3.md for every b and every floor at once.  The rules and definitions are typed in from the text of the note.  Needs python-sat; solver answers, no stored proofs.
Step: a tiling in which no rule applies and (T), (F), (C) hold on all floors below w, but fail for a domino e on floor w.  Windows: up to 4 rows on each side of e (wall at distance 0..3, or open),
floors 1..w for w <= 5, else the top 5 floors with an open bottom.        usage: width3_windows.py [number of a rule to leave out]"""
import sys,itertools,time
sys.argv,ARG=[sys.argv[0]],sys.argv[1:]
import width4_check as cf
from pysat.solvers import Solver
Y=lambda x,r,f:(x,r,f,1); G=lambda x,u,r,f:(min(x,u),r,f,0); below=lambda x,r,f:(x,r,f-1,2); above=lambda x,r,f:(x,r,f,2)
RU={i:[] for i in range(1,13)}
hor=[(Y(0,0,0),(0,0),(0,1)),(Y(1,0,0),(1,0),(1,1)),(G(0,1,0,0),(0,0),(1,0))]
for d,p,q in hor: RU[1].append([d,(*d[:2],-1,d[3])]); RU[4].append([d,below(*p,-1),below(*q,-1)])
for x,u in ((0,1),(1,0),(1,2),(2,1)):
    e=Y(x,0,0)
    RU[2].append([e,Y(u,0,0)]); RU[3]+=[[e,G(x,u,0,-1),above(u,1,-1)],[e,G(x,u,1,-1),above(u,0,-1)]]; RU[5].append([e,above(u,0,-1),above(u,1,-1)]); RU[6].append([e,G(x,u,0,-1),G(x,u,1,-1)])
    RU[7].append([e,below(x,0,-1),G(x,u,1,-1),Y(u,0,-2)]); RU[8].append([e,below(x,0,-1),below(u,0,-1),G(x,u,1,-1)])
    RU[12].append([e,below(x,0,-1),Y(x,1,-1),G(x,u,1,-2),above(u,1,-1),above(u,2,-1)])
RU[9].append([Y(0,0,0),G(0,1,0,-1),G(1,2,1,-1),above(1,1,0),above(2,1,0)]); RU[10].append([Y(0,0,0),G(1,2,0,-1),below(1,1,0),above(1,0,0),above(2,0,0)])
RU[11].append([Y(1,0,0),Y(1,0,-2),G(1,2,0,-1),G(0,1,1,-1),below(0,0,-1),below(2,1,-1)])
drop=int(ARG[0]) if ARG else 0; a=3
P={cf.norm(S,False) for i,L in RU.items() if i!=drop for A in L for S in (A,cf.fx(A,a),cf.fy(A),cf.fy(cf.fx(A,a)))}
moves=[cf.descent(tuple(sorted(p)),0) for p in P]; assert None not in moves; print(f'{len(P)} rules with reflections, each lowers (Y,X) on every floor in at most {max(moves)} moves')
R,K=4,5; n=0; bad=[]; t0=time.time()
for w in range(2,K+2):
  F=min(w,K); lowopen=w>K
  for L,Q,e in itertools.product(range(R+1),range(R+1),[(0,0,0,1),(1,0,0,1),(2,0,0,1),(0,0,0,0),(1,0,0,0)]):
    m=1+(e[3]==1); y0,y1=-L,m-1+Q; var={}; V=lambda d:var.setdefault(d,len(var)+1); fresh=lambda:V(('aux',len(var))); s=Solver('glucose4')
    for c in itertools.product(range(a),range(y0,y1+1),range(1-F,1)):
        o=[]
        for j in range(3):
            for g in (0,-1):
                d=tuple(c[i]+g*(i==j) for i in range(3))+(j,); p,p2=cf.cells(d); out=p2 if g==0 else p
                if not 0<=out[0]<a or (out[1]<y0 and L<R) or (out[1]>y1 and Q<R) or (out[2]<1-F and not lowopen): continue
                o.append(V(d))
        s.add_clause(o); [s.add_clause([-u,-v]) for u,v in itertools.combinations(o,2)]
    N0=len(var); has=lambda d:var.get(d,0)                                    # 0: not possible (outside the base)
    for S in P:
        X=max(c[0] for d in S for c in cf.cells(d)); 
        for dz in range(1-F,1):
            for dy in range(y0,y1+1):
                T=[(x,y+dy,z+dz,j) for x,y,z,j in S]
                if all(has(d) for d in T) and all(1-F<=c[2]<=(1 if d[3]==2 else 0) for d in T for c in cf.cells(d)): s.add_clause([-V(d) for d in T])
    def AND(l):
        if not all(l): return 0
        v=fresh(); [s.add_clause([-v,x]) for x in l]; s.add_clause([v]+[-x for x in l]); return v
    def OR(l):
        l=[x for x in l if x]; v=fresh(); [s.add_clause([v,-x]) for x in l]; s.add_clause([-v]+l); return v
    def full(d):                                                             # needs the floor below in view; floor 1 is full
        x,r,f,j=d
        if f==1-F: return None if lowopen else True
        return AND([has(Y(x,r-1,f-1)),has(Y(x,r+1,f-1))]) if j==1 else OR([AND([has(Y(x,r,f-1)),has(Y(x+1,r-1,f-1))]),AND([has(Y(x+1,r,f-1)),has(Y(x,r-1,f-1))])])
    def lemma(d):                                                            # literals that must hold if d is present
        x,r,f,j=d; o=[]; h=f-1
        if j==1 and x!=1: g=(lambda q:G(0,1,q,h)) if x==0 else (lambda q:G(1,2,q,h)); o.append(OR([AND([has(Y(x,r-1,h)),has(Y(x,r+1,h))]),AND([has(g(r)),has(Y(x,r+1,h))]),AND([has(Y(x,r-1,h)),has(g(r+1))])]))
        elif j==1: A,B=(lambda q:G(0,1,q,h)),(lambda q:G(1,2,q,h)); o.append(OR([AND([has(Y(1,r-1,h)),has(Y(1,r+1,h))]),AND([has(B(r)),has(A(r+1))]),AND([has(A(r)),has(B(r+1))])]))
        else: o.append(OR([full(d),has(G(1,2,r,h) if x==0 else G(0,1,r,h))]))
        for c in cf.cells(d):                                                # (F)
            for u in ((c[0],c[1],h,1),(c[0],c[1]-1,h,1),(c[0],c[1],h,0),(c[0]-1,c[1],h,0)):
                if has(u):
                    fu=full(u)
                    if fu is None: continue
                    if fu is not True: v=fresh(); s.add_clause([-v,-V(u)]+([fu] if fu else [])); s.add_clause([v,V(u)]); fu and s.add_clause([v,-fu]); o.append(v)
        if j==1: o+=[-has(below(u,q,h)) for u in (x-1,x+1) if 0<=u<a for q in (r,r+1) if has(below(u,q,h))]
        return o
    for d in list(var):
        if d[0]=='aux' or d[3]==2 or d==e: continue
        ys=[c[1] for c in cf.cells(d)]
        if d[2]<0 and d[2]>1-F and all((y-y0>=2 or L<R) and (y1-y>=2 or Q<R) and y0<=y<=y1 for y in ys):   # a neighbour two rows off is in view, or lies beyond a wall
            for v in lemma(d): s.add_clause([-V(d),v])
    g=lemma(e); s.add_clause([V(e)]); s.add_clause([-v for v in g]); n+=1
    if s.solve(): bad.append((w,L,Q,e))
    s.delete()
print(f'drop {drop}: {n} windows, {len(bad)} with a violation {bad[:4]} ({time.time()-t0:.0f}s)')
