"""Replays the descent patterns.
A pattern is a set of dominoes ((x,y),(x',y'),z,z'), floors from 0.  Claim: using only flips and trits inside the cells of the pattern one reaches
another tiling of the same cells with  change of Phi = dp  and change of the number of horizontal dominoes = dn, where Phi = sum of (z+1) over horizontals.
Moves are alternating cycles of length 4 in a unit square (flips) and of length 6 in a unit cube.  A hexagon that misses two opposite cells of the cube
is a trit; one that misses two adjacent cells is the composition of two flips.  So every step is made of flips and trits.
usage: replay_patterns.py patterns/6x6x6.txt part/parts"""
import sys
ST=((1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1))
def moves(m):
    """m: cell -> partner.  yields cell cycles (c0,c1,...) with c0c1, c2c3, ... dominoes"""
    for c0,c1 in m.items():
        for d in ST:
            c2=(c1[0]+d[0],c1[1]+d[1],c1[2]+d[2])
            if c2 not in m or c2==c0: continue
            c3=m[c2]
            if c3 in (c0,c1): continue
            if abs(c3[0]-c0[0])+abs(c3[1]-c0[1])+abs(c3[2]-c0[2])==1:
                if c0<min(c1,c2,c3): yield (c0,c1,c2,c3)
                continue
            for e in ST:
                c4=(c3[0]+e[0],c3[1]+e[1],c3[2]+e[2])
                if c4 not in m: continue
                c5=m[c4]
                P=(c0,c1,c2,c3,c4,c5)
                if len(set(P))<6 or c0!=min(P): continue
                if abs(c5[0]-c0[0])+abs(c5[1]-c0[1])+abs(c5[2]-c0[2])!=1: continue
                if all(max(p[i] for p in P)-min(p[i] for p in P)==1 for i in range(3)): yield P
def cost(m):
    H=[c for c,q in m.items() if c[2]==q[2]]
    return sum(c[2]+1 for c in H)//2,len(H)//2
def reach(pat,dp,dn,cap=300000):
    m={}
    for p,q,z,w in pat:
        a,b=(*p,z),(*q,w); assert sum(abs(i-j) for i,j in zip(a,b))==1 and a not in m and b not in m; m[a]=b; m[b]=a
    f0,h0=cost(m); key=lambda m:tuple(sorted(m.items())); seen={key(m)}; st=[m]
    for m in st:
        f,h=cost(m)
        if (f-f0,h-h0)==(dp,dn): return len(st)
        if len(st)>cap: break
        for P in moves(m):
            k=len(P); r=dict(m)
            for i in range(1,k,2): r[P[i]]=P[(i+1)%k]; r[P[(i+1)%k]]=P[i]
            kk=key(r)
            if kk not in seen: seen.add(kk); st.append(r)
    return 0
if __name__=='__main__':
    i,k=map(int,sys.argv[2].split('/')); bad=0; n=0; big=0
    for j,l in enumerate(open(sys.argv[1])):
        if j%k!=i: continue
        dp,dn,pat=eval(l); r=reach(pat,dp,dn); n+=1; big=max(big,r)
        if not r: bad+=1; print('FAILED',l[:200])
    print(f'part {i}/{k}: {n} patterns checked, {bad} failed, largest search {big} tilings',flush=True)
