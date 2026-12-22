"""The pyramid lemma on 2 x b, all b and all heights, by finite windows (COMPRESSION.md, Lemma 5).
Order tilings by Y = sum of floors of y-dominoes (long direction), then by X = the same for x-dominoes.  STUCK = no composite of at most DEPTH moves lowers.
Claim, for a horizontal domino on floor w >= 2 of a stuck tiling (in particular the dominoes named must exist):
 (a) under a y-domino (x; y,y+1) lie the y-dominoes (x; y-1,y) and (x; y+1,y+2);
 (b) under an x-domino at y lie (0; y-1,y),(1; y,y+1) or (0; y,y+1),(1; y-1,y);
 (c) next to a y-domino (x; y,y+1), the cells (1-x; y) and (1-x; y+1) of the same floor are not covered from below.
(c) follows from (a) by hand (a staircase of verticals would have to start below floor 1), so it is only used here, on floors < w, not tested.
RULES = 1 uses only the six rules of the hand proof instead of all composites.
Induction on w.  Windows, with a violation of the claim at the domino on the top floor w:
  real: floors 1..F, w = F, for F = 2..Fmax;   cut: floors w-Fmax+1..w, for every w > Fmax.
Rows: L before and M after the domino, 0..R-1 = wall at that distance, R = open.  Cells on an open side, on floor w and on a cut bottom floor may stay
uncovered, which allows everything outside.  Only composites inside the window that lower the order at EVERY w of the case are used.  The claim is
assumed for all dominoes on floors 2..w-1, as far as the window shows it.  Needs python-sat; solver answers without proofs.
usage: strip_lemma.py R Fmax [RULES]"""
import sys, itertools
from strip import Base, six
from pysat.solvers import Solver
def pic(B,T):
    g={}
    for v in T:
        p,q=B.dom[v]; g[p],g[q]='ud' if p[2]!=q[2] else 'v^' if p[0]!=q[0] else '><'
    return '\n'.join('      '+'   '.join(''.join(g.get((x,y,z),'.') for y in range(B.b)) for z in range(B.n)) for x in range(2))
def formula(B,cut,kind,l,r,R,hyp=True,viol=True):
    N,F,Yn=B.num,B.n,B.b; top=F-1; wl,wr=l<R,r<R; isx=lambda v:B.dom[v][0][0]!=B.dom[v][1][0]; at={c:[] for c in B.cells}
    def low(A,C):
        d={(k,j):0 for k in 'yx' for j in 'sn'}
        for S,g in ((C,1),(A,-1)):
            for v in S:
                if v in B.hor: k='x' if isx(v) else 'y'; d[k,'s']+=g*(B.dom[v][0][2]+1); d[k,'n']+=g
        ys,yn,xs,xn=d['y','s'],d['y','n'],d['x','s'],d['x','n']
        if not cut: return (ys,xs)<(0,0)
        ys+=yn; xs+=xn                                                       # smallest shift is one floor
        return (yn<=0 and ys<0) or (yn==0==ys and xn<=0 and xs<0)
    for v,(p,q) in B.dom.items(): at[p].append(v); at[q].append(v)
    cl=[]
    for c in B.cells:
        if not (c[2]==top or (cut and c[2]==0) or (not wl and c[1]==0) or (not wr and c[1]==Yn-1)): cl.append(at[c])
        cl+=[[-p,-q] for p,q in itertools.combinations(at[c],2)]
    cl+=[[-v for v in A] for A,C in B.comp if low(A,C)]
    H=lambda x,y,z: N.get(((x,y,z),(x,y+1,z)))
    if hyp:
        for z in range(0 if cut else 1,top):
            for y in range(Yn):
                v=N[(0,y,z),(1,y,z)]
                if (y==0 and wl) or (y==Yn-1 and wr): cl.append([-v])
                elif z and 0<y<Yn-1: cl+=[[-v,p,q] for p in (H(0,y-1,z-1),H(1,y,z-1)) for q in (H(0,y,z-1),H(1,y-1,z-1))]
                if y+1<Yn:
                    for x in (0,1):
                        v=H(x,y,z)
                        if (y==0 and wl) or (y+1==Yn-1 and wr): cl.append([-v]); continue
                        if z and y>0: cl.append([-v,H(x,y-1,z-1)])
                        if z and y+2<Yn: cl.append([-v,H(x,y+1,z-1)])
        for z in range(1,top):                                               # (c) on floors < w
            for x in (0,1):
                for y in range(Yn-1):
                    for q in (y,y+1): cl.append([-H(x,y,z),-N[(1-x,q,z-1),(1-x,q,z)]])
    cl.append([H(0,l,top)] if kind=='y' else [N[(0,l,top),(1,l,top)]])
    if viol:
        for P in ([(H(0,l-1,top-1),H(0,l+1,top-1))] if kind=='y' else [(H(0,l-1,top-1),H(1,l,top-1)),(H(0,l,top-1),H(1,l-1,top-1))]):
            if None not in P: cl.append([-P[0],-P[1]])
    return cl
if __name__=='__main__':
    R,Fmax=int(sys.argv[1]),int(sys.argv[2]); RU=len(sys.argv)>3; memo={}; bad=cases=0; sane=0
    for F,cut in [(f,False) for f in range(2,Fmax+1)]+[(Fmax,True)]:
        for kind,l,r in itertools.product('yx',range(R+1),range(R+1)):
            Yn=l+(1 if kind=='x' else 2)+r
            if (Yn,F) not in memo: memo[Yn,F]=Base(2,Yn,F,2); allc=memo[Yn,F].comp; memo[Yn,F].comp=six(memo[Yn,F]) if RU else allc; assert all(c in allc for c in memo[Yn,F].comp)
            B=memo[Yn,F]; cases+=1
            with Solver(name='cadical195',bootstrap_with=formula(B,cut,kind,l,r,R)) as s:
                if s.solve():
                    bad+=1; T={v for v in s.get_model()[:len(B.num)] if v>0}
                    if bad<=4: print(f'  not forced: {kind}-domino, {"floor >"+str(F) if cut else "floor "+str(F)}, left {l if l<R else "open"}, right {r if r<R else "open"}\n'+pic(B,T))
            with Solver(name='cadical195',bootstrap_with=formula(B,cut,kind,l,r,R,viol=False)) as s: sane+=s.solve()
    print(f'R={R} Fmax={Fmax} {"six rules" if RU else "all composites of two moves"}: {cases} windows, {bad} where the claim is not forced; {sane} windows do contain such a domino when the claim is allowed to hold',flush=True)
