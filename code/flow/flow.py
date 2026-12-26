"""The proof of notes/EVERYBOX.md as an algorithm: takes a tiling of a box a x b x n, ab even, to one without vertical dominoes.
Every flip and trit is checked cell by cell.  Standard library only.

Site s = unit face, vertex v = corner of faces.  deg_v(s) = number of horizontal dominoes of s (both floors) lying in the block of v.
Ends at v, at most one per face:   black covered: deg 2 -> OUT, deg 0 -> IN;  white covered: deg 2 -> IN, deg 0 -> OUT;
black charge (vertical, hole): IN at the vertices with deg 0;  white charge: OUT there.
Asserted all the way:  Lemma 1 at every vertex;  Lemma 3 (a) a vertex is met twice only in the alternating pattern, (b) no site is used twice,
(c) sites of a line joined by a domino are consecutive;  Lemma 4, by carrying the lines out;  Lemma 5 whenever no line joins two verticals.
usage: flow.py a b n trials seed      random tilings
       flow.py frozen                 the tilings END (7x7x8) and CORNER (8x8x8) of code/twist/frozen_windows.py, 20 random pairings each"""
import sys,os,random,itertools
D=[(1,0),(0,1),(-1,0),(0,-1)]
class Box:
    def __init__(s,a,b,n,p): s.a,s.b,s.n,s.p=a,b,n,p; s.moves=[0,0]          # p: cell -> partner cell
    def flip(s,A,B):                                                         # A,B parallel dominoes side by side -> the other pairing
        (c,d),(e,f)=A,B; p=s.p
        assert p[c]==d and p[e]==f and len({c,d,e,f})==4
        adj=lambda u,v:sum(abs(i-j) for i,j in zip(u,v))==1
        if not adj(c,e): e,f=f,e
        assert adj(c,e) and adj(d,f)
        p[c]=e;p[e]=c;p[d]=f;p[f]=d; s.moves[0]+=1
    def trit(s,cube):                                                        # three dominoes inside the cube, one per direction -> the other three
        p=s.p; ds={frozenset((c,p[c])) for c in cube if p[c] in cube}
        assert len(ds)==3
        assert {next(i for i in range(3) if min(d)[i]!=max(d)[i]) for d in ds}=={0,1,2}
        cells={c for d in ds for c in d}                                     # the six cells form a hexagon
        adj=lambda u,v:sum(abs(i-j) for i,j in zip(u,v))==1
        for c in list(cells):
            q=[d for d in cells if adj(c,d) and p[c]!=d]; assert len(q)==1
        new={c:next(d for d in cells if adj(c,d) and p[c]!=d) for c in cells}
        p.update(new); s.moves[1]+=1
    def check(s):
        for c,d in s.p.items(): assert s.p[d]==c and sum(abs(i-j) for i,j in zip(c,d))==1
        assert len(s.p)==s.a*s.b*s.n
class Slab:                                                                  # floors z and z+1 of a box
    def __init__(s,B,z): s.B,s.z=B,z
    def look(s):
        B,z=s.B,s.z; s.k={}; s.dirs={}                                       # kind: 'c' covered twice, 'v' vertical, 'h' hole in one or two floors
        for x in range(B.a):
            for y in range(B.b):
                q0,q1=B.p[x,y,z],B.p[x,y,z+1]; t=(x,y)
                if q0==(x,y,z+1): s.k[t]='v'; s.dirs[t]=[]; continue
                ds=[(q[0]-x,q[1]-y) for q,zz in((q0,z),(q1,z+1)) if q[2]==zz]
                s.k[t]='c' if len(ds)==2 else 'h'; s.dirs[t]=ds
    def faces(s,v):                                                          # the four faces at v in cyclic order, with the sign vector from face centre to v
        i,j=v; return [((i,j),(-1,-1)),((i-1,j),(1,-1)),((i-1,j-1),(1,1)),((i,j-1),(-1,1))]
    def deg(s,t,sg): return sum(1 for d in s.dirs[t] if d[0]*sg[0]+d[1]*sg[1]==1)
    def end(s,t,sg):                                                         # +1 = IN, -1 = OUT, 0 = none
        if t not in s.k: return 0
        g=s.deg(t,sg); black=(t[0]+t[1])%2==0
        if s.k[t]=='c': r=1-g
        else: r=1 if g==0 else 0
        return r if black else -r
    def ends(s,v): return [s.end(t,sg) for t,sg in s.faces(v)]
    def corner(s,v): return v[0] in(0,s.B.a) and v[1] in(0,s.B.b)
    def conserve(s):
        for i in range(s.B.a+1):
            for j in range(s.B.b+1):
                e=sum(s.ends((i,j)))
                if s.corner((i,j)):
                    c=(min(i,s.B.a-1),min(j,s.B.b-1)); assert e==(1 if sum(c)%2==0 else -1)
                else: assert e==0,(i,j)
    def across(s,t,v):                                                       # the arc of t with one end at v: its other end
        ds=s.dirs[t]; sg=(2*(v[0]-t[0])-1,2*(v[1]-t[1])-1)
        if ds[0]==ds[1]: d=ds[0]; sg=(-sg[0],sg[1]) if d[0] else (sg[0],-sg[1])
        else: sg=(-sg[0],-sg[1])
        return (t[0]+(sg[0]+1)//2,t[1]+(sg[1]+1)//2)
    def pairing(s,rnd):                                                      # non-crossing pairing at every vertex: IN face index -> OUT face index
        s.pair={}
        for i in range(s.B.a+1):
            for j in range(s.B.b+1):
                e=s.ends((i,j)); I=[k for k in range(4) if e[k]==1]; O=[k for k in range(4) if e[k]==-1]
                if s.corner((i,j)): continue
                if len(I)==1: s.pair[i,j]={I[0]:O[0]}
                elif len(I)==2:
                    if (I[0]-I[1])%2==0: r=rnd.choice((1,3)); s.pair[i,j]={k:(k+r)%4 for k in I}
                    else: s.pair[i,j]={k:next(o for o in O if (o-k)%4 in(1,3)) for k in I}
    def line(s,t,v,stop=None):                                               # from the charge t through its vertex v; list of (vertex, site leaving it); last site None at a corner
        L=[]; src=t
        while True:
            if s.corner(v) and not (L==[] and t is None): L.append((v,None)); return L
            f=s.faces(v)
            if t is None: o=next(k for k in range(4) if f[k][0] in s.k);
            else: o=s.pair[v][next(k for k in range(4) if f[k][0]==t)]
            t=f[o][0]; L.append((v,t))
            if s.k[t]!='c': return L
            v=s.across(t,v)
    def simple(s,L):                                                         # cut out loops, Lemma 3 (a)
        L=list(L); cut=0
        while True:
            seen={}; hit=None
            for i,(v,t) in enumerate(L):
                if v in seen: hit=(seen[v],i); break
                seen[v]=i
            if hit is None: return L,cut
            i,j=hit; e=s.ends(L[i][0]); assert all(e) and e[0]==e[2]!=e[1],'Lemma 3 (a)'
            L=L[:i]+[(L[i][0],L[j][1])]+L[j+1:]; cut+=1
    def clean(s,L):                                                          # Lemma 3 (b), (c)
        A=[t for v,t in L if t is not None and s.k[t]=='c']; assert len(set(A))==len(A),'Lemma 3 (b)'
        ix={t:i for i,t in enumerate(A)}
        for t in A:
            for d in s.dirs[t]:
                q=(t[0]+d[0],t[1]+d[1])
                if q in ix: assert (sum(q)%2==1 and ix[q]+1==ix[t]) or (sum(t)%2==1 and ix[t]+1==ix[q]),'Lemma 3 (c)'
    # moves inside the slab
    def c(s,t,f): return (t[0],t[1],s.z+f)
    def vert(s,t): assert s.B.p[s.c(t,0)]==s.c(t,1); return (s.c(t,0),s.c(t,1))
    def annihilate(s,x,y): s.B.flip(s.vert(x),s.vert(y))
    def step(s,x,t):                                                         # vertical x -> covered site t of the same colour
        p=s.B.p; w=[p[s.c(t,f)] for f in(0,1)]; w2=[q[:2] for q in w]
        if w2[0]==w2[1]: s.B.flip((s.c(t,0),w[0]),(s.c(t,1),w[1])); s.annihilate(x,w2[0])
        else: s.B.trit({(i,j,s.z+f) for i in(x[0],t[0]) for j in(x[1],t[1]) for f in(0,1)})
        s.vert(t)
    def emit(s,q,b):                                                         # both dominoes of q and of b lie in one block -> verticals q and b
        p=s.B.p
        for f in(0,1):
            if p[s.c(q,f)]!=s.c(b,f): s.B.flip((s.c(q,f),p[s.c(q,f)]),(s.c(b,f),p[s.c(b,f)]))
        s.B.flip((s.c(q,0),s.c(b,0)),(s.c(q,1),s.c(b,1)))
    def run(s,start,L):                                                      # carry out a line that starts at black vertical `start` (None: at a white corner)
        A=[t for v,t in L if t is not None]; end=A[-1] if A and s.k[A[-1]]!='c' else None
        if end is not None: A=A[:-1]
        blk=lambda t:sum(t)%2==0
        cur=start; i=0
        while i<len(A):
            if blk(A[i]):
                if i and not blk(A[i-1]): cur=A[i]                           # already emitted below
                else: s.step(cur,A[i]); cur=A[i]
                i+=1; continue
            j=i
            while j<len(A) and not blk(A[j]): j+=1
            if j==len(A): w=end; assert end is not None and s.B.p[s.c(end,0)]==s.c(end,1); k=j-1; end=None
            else: s.emit(A[j-1],A[j]); w=A[j-1]; k=j-2
            while k>=i: s.step(w,A[k]); w=A[k]; k-=1
            if cur is not None: s.annihilate(cur,w)
            cur=None if j==len(A) else A[j]; i=j
        if end is not None and cur is not None: s.annihilate(cur,end)
    def count(s): return sum(k=='v' for k in s.k.values())
    def lines(s,rnd):
        """all lines from black verticals and from white corners -> ('reduce',start,L) if one joins two verticals, else the corner lines"""
        s.look(); s.conserve(); s.pairing(rnd); a,b=s.B.a,s.B.b; kb=[]; kw=[]
        for t,k in s.k.items():
            if k=='v' and sum(t)%2==0:
                for i,j in((0,0),(1,0),(0,1),(1,1)):
                    L=s.line(t,(t[0]+i,t[1]+j)); e=L[-1][1]
                    if e is None: kb.append((t,L))
                    elif s.k[e]=='v': return ('reduce',t,L)
        for c in itertools.product((0,a-1),(0,b-1)):
            if sum(c)%2 and s.k[c]!='h':
                L=s.line(None,(c[0] and a,c[1] and b)); e=L[-1][1]
                if e is not None and s.k[e]=='v': kw.append((None,L))
        H=lambda col:sum(2-len(s.dirs[t]) for t,k in s.k.items() if k=='h' and sum(t)%2==col)
        co=[c for c in itertools.product((0,a-1),(0,b-1)) if s.k[c]=='h']
        e=2*s.count()-H(0)-H(1); hb=sum(sum(c)%2==0 for c in co); hw=len(co)-hb
        assert e<=min(len(kw)-hb,len(kb)-hw),('Lemma 5',e,len(kw),hb,len(kb),hw)
        return ('none',e,kb,kw,co)
    def do(s,start,L):
        L,cut=s.simple(L); s.clean(L); s.run(start,L); return len(L),cut
def total(B): return sum(1 for c,d in B.p.items() if d[2]>c[2])
def reduce_box(B,rnd,st):
    """to a tiling without verticals, following the proof"""
    B.check(); n=B.n
    while total(B):
        again=False; info={}
        for z in range(n-1):
            S=Slab(B,z)
            while True:
                r=S.lines(rnd)
                if r[0]!='reduce': info[z]=r; break
                t0=total(B); l,cut=S.do(r[1],r[2]); assert total(B)==t0-2; st['len']=max(st['len'],l); st['cut']+=cut; st['red']+=1; again=True
        if again: continue
        # no line joins two verticals: find neighbours with e = 2 and e >= 0 and use the corners
        u=[0]+[sum(1 for x in range(B.a) for y in range(B.b) if B.p[x,y,z]==(x,y,z+1)) for z in range(n-1)]+[0]
        pr=[(z,z2) for z in range(n-1) for z2 in(z-1,z+1) if 0<=z2<n-1 and info[z][1]==2 and info[z2][1]>=0]
        assert pr,('no pair',u)
        z,z2=pr[0]; S=Slab(B,z); S2=Slab(B,z2); st['corner']+=1; t0=total(B)
        t,L=info[z][2][0]; S.look(); S.do(t,L); c=next(c for c in itertools.product((0,B.a-1),(0,B.b-1)) if sum(c)%2==0 and B.p[(*c,z)]==(*c,z+1)); assert total(B)==t0
        r=S2.lines(rnd)
        if r[0]=='reduce': S2.do(r[1],r[2]); assert total(B)==t0-2; st['red']+=1; continue
        assert r[3],'F3'
        S2.do(*r[3][0]); assert total(B)==t0
        r=S.lines(rnd); assert r[0]=='reduce','F2'
        S.do(r[1],r[2]); assert total(B)==t0-2; st['red']+=1
    B.check()
def random_box(a,b,n,rnd,bias=1.0):                                          # random perfect matching (augmenting paths in random order); bias > 1 prefers verticals
    cells=[(x,y,z) for x in range(a) for y in range(b) for z in range(n)]; p={}
    def nb(c):
        l=[]
        for i in range(3):
            for d in(-1,1):
                q=list(c); q[i]+=d
                if 0<=q[0]<a and 0<=q[1]<b and 0<=q[2]<n: l.append((rnd.random()/(bias if i==2 else 1),tuple(q)))
        return [q for _,q in sorted(l)]
    bl=[c for c in cells if sum(c)%2==0]; rnd.shuffle(bl)
    for c in bl:
        for q in nb(c):
            if q not in p: p[c]=q; p[q]=c; break
    for c in bl:
        if c in p: continue
        par={}; Q=[c]; seen={c}; fin=None
        while fin is None:
            new=[]
            for u in Q:
                for q in nb(u):
                    if q in par: continue
                    par[q]=u
                    if q not in p: fin=q; break
                    if p[q] not in seen: seen.add(p[q]); new.append(p[q])
                if fin: break
            Q=new
        q=fin
        while True:
            u=par[q]; nx=p.get(u); p[u]=q; p[q]=u
            if u==c: break
            q=nx
    return Box(a,b,n,p)
def frozen(rnd):
    sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','twist')); import frozen_windows as F
    for name in('END','CORNER'):
        p,*size=F.parse(getattr(F,name))
        for ax in(0,1,2):                                                    # each direction in turn is the vertical one, if the base area is even
            q=lambda c:(c[(ax+1)%3],c[(ax+2)%3],c[ax]); a,b,n=q(size)
            if a*b%2: continue
            st=dict(red=0,corner=0,cut=0,len=0); mv=[0,0]
            for _ in range(20): B=Box(a,b,n,{q(c):q(d) for c,d in p.items()}); v=total(B); reduce_box(B,rnd,st); mv[0]+=B.moves[0]; mv[1]+=B.moves[1]
            print(f'{name} as {a}x{b}x{n}: {v} verticals, 20 runs to zero; {show(st)}; flips {mv[0]} trits {mv[1]}; every claim held',flush=True)
def show(st): return f"{st['red']} pairs removed, {st['corner']} corner steps, {st['cut']} loops cut, longest line {st['len']}"
if __name__=='__main__':
    if sys.argv[1]=='frozen': frozen(random.Random(5)); sys.exit()
    a,b,n,T,seed=map(int,sys.argv[1:6]); assert a*b%2==0; rnd=random.Random(seed); st=dict(red=0,corner=0,cut=0,len=0); mv=[0,0]; v0=0
    for i in range(T):
        B=random_box(a,b,n,rnd,rnd.choice((.3,1,1,3,10))); v0+=total(B); reduce_box(B,rnd,st); mv[0]+=B.moves[0]; mv[1]+=B.moves[1]
    print(f'{a}x{b}x{n}: {T} random tilings, {v0} verticals removed; {show(st)}; flips {mv[0]} trits {mv[1]}; every claim held',flush=True)
