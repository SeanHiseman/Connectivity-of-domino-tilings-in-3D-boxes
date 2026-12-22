"""Separate check of the strip theorem of COMPRESSION.md: list every tiling of 2 x b x n minus any set of top cells with exactly one horizontal top domino, and look for a
lower cost within DEPTH moves.  The cost is z for x-dominoes on floor z and L*z for y-dominoes (search with moves.py).  Takes every K-th tiling.  usage: strip_brute.py b n DEPTH L I/K"""
import sys, time
from moves import nbrs
sys.setrecursionlimit(10000); b,n,D,L=map(int,sys.argv[1:5]); I,K=map(int,sys.argv[5].split('/')); t0=time.time(); tot=done=bad=0
C=lambda T: sum((p[2]+1)*(1 if p[0]!=q[0] else L) for p,q in T if p[2]==q[2]); cells=[(x,y,z) for z in range(n) for y in range(b) for x in range(2)]
def lowers(S):
    c0=C(S); lay=[S]; seen={S}
    for _ in range(D):
        new=[]
        for s in lay:
            for u in nbrs(s):
                if C(u)<c0: return True
                if u not in seen: seen.add(u); new.append(u)
        lay=new
    return False
def rec(i,used,T,tops):
    global tot,done,bad
    while i<len(cells) and cells[i] in used: i+=1
    if i==len(cells):
        if tops: 
            tot+=1
            if tot%K==I: done+=1; bad+=not lowers(frozenset(T))
        return
    c=cells[i]; top=c[2]==n-1
    if top: rec(i+1,used,T,tops)
    for k in range(3):
        d=(c[0]+(k==0),c[1]+(k==1),c[2]+(k==2))
        if d[0]<2 and d[1]<b and d[2]<n and d not in used and not (top and tops):
            used|={c,d}; T.append((c,d)); rec(i+1,used,T,tops+top); T.pop(); used-={c,d}
rec(0,set(),[],0); print(f'2x{b} n={n} depth {D} L={L}: {done} of {tot} tilings tested, {bad} stuck ({time.time()-t0:.0f}s)',flush=True)
