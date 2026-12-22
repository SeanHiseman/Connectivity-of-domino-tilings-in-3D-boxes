"""Second exact check of the weights in NOMOVES.md, section 2, built only from the formula for L.  Needs numpy.
Claim: with cube weights L_z(x,y), z=1..k, and square weights L_0 on floor 1, there are cell potentials P with P(domino) <= weight around it and
sum P > 2*sum(L_z)+sum(L_0).  usage: second_check.py bmax i/k.  The potentials are recomputed here from s_z, and all inequalities are tested as integers."""
import sys
import numpy as np
def run(a,b):
    k=(b+1)//2; r=1 if b%2 else 2; W=4*b*8+16; O=W//2*2                      # doubled coordinates on a long line, periodic images inside
    N=6*b+40; pos=lambda y2:y2+4*N                                             # y2 = 2*y
    line=np.zeros(8*N+1,dtype=object); line[:]=0
    for i in range(-3,4):
        line[pos(b+4*b*i)]+=1; line[pos(-b+4*b*i)]-=1                          # eps_{b/2}
    sh=lambda f,s2: np.roll(f,s2)
    for _ in range(r): line=sh(line,1)+sh(line,-1)
    C=lambda f,m: sum((sh(f,2*(-m+1+2*j)) for j in range(m)),line*0)
    K=lambda f,j: sum((sh(f,2*i) for i in range(-j,j+1)),line*0)
    L=np.zeros((k+2,a+1,b+1),dtype=object)
    for x in range(a+1):
        c=C(line,min(x,a-x))
        for z in range(k+1):
            f=K(c,k-z); L[z,x]=[f[pos(2*y)] for y in range(b+1)]
    assert (L>=0).all() and all((L[:,x]==0).all() for x in (0,a)) and (L[:,:,0]==0).all() and (L[:,:,b]==0).all()
    s=L[:,:-1,:-1]+L[:,1:,:-1]+L[:,:-1,1:]+L[:,1:,1:]                            # s[z] over sites, z=1..k used
    P=np.zeros((k+2,a,b),dtype=object)
    for z in range(k,0,-1): P[z]=s[z]-P[z+1]
    worst=None
    for z in range(1,k+2):
        G=L[z-1]+(L[z] if z<=k else 0)                                           # weight at vertex from the floors' two cubes (or square L_0 below floor 1)
        dx=G[1:-1,:-1]+G[1:-1,1:]-(P[z][:-1]+P[z][1:]); dy=G[:-1,1:-1]+G[1:,1:-1]-(P[z][:,:-1]+P[z][:,1:])
        assert (dx>=0).all() and (dy>=0).all()
        if z<=k: assert (s[z]-(P[z]+P[z+1])>=0).all()
    gain=P[1:].sum()-2*L[1:k+1].sum()-L[0].sum(); assert (P[k+1]==0).all(); assert gain==2*(a-1),(a,b,gain); return gain
c=0
i,k=map(int,sys.argv[2].split('/'))
for b in range(2,int(sys.argv[1])+1):
    if b%k!=i: continue
    for a in range(2,b+1): run(a,b); c+=1
print(sys.argv[2],c,'bases: weights nonnegative, every domino inequality holds, gain exactly 2(a-1)')
