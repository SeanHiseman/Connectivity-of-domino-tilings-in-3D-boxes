"""Exact test of Theorem A of TILEABLE.md for ALL balanced V at once.  Needs numpy.  Tilings = |W_0| disjoint paths W_0 x {0} -> P x {n}; by Menger a violator is a vertex
cut of size < |W_0|, for some P with |P| = |W_0|.  State after floor k: (Z_{k-1}, Z_k), the reached sites; cost = cut vertices used.
One sweep over sites does the minimum over Z_{k-1}.  usage: check_tileable.py a b"""
import sys, time
import numpy as np
a,b=map(int,sys.argv[1:3]); t=(a+b-1)//2; t0=time.time()
W=[[(x,y) for x in range(a) for y in range(b) if (x+y)%2==c] for c in (0,1)]; ix=[{s:i for i,s in enumerate(w)} for w in W]
def nbr(c):                                              # for every subset of W_c: mask of neighbours in W_{1-c}
    one=[sum(1<<ix[1-c][q] for q in ((x+1,y),(x-1,y),(x,y+1),(x,y-1)) if q in ix[1-c]) for x,y in W[c]]
    r=np.zeros(1<<len(W[c]),dtype=np.int32)
    for i,m in enumerate(one): r[1<<i:2<<i]=r[:1<<i]|m
    return r
N=[nbr(0),nbr(1)]; pop=lambda n: np.array([bin(i).count('1') for i in range(n)],dtype=np.int16)
INF=100; n0,n1=len(W[0]),len(W[1]); p0,p1=pop(1<<n0),pop(1<<n1)
# f[Z_k, Z_{k-1}] as array [current class][previous class]
f=np.full((1<<n0,1<<n1),INF,dtype=np.uint8); f[:,0]=n0-p0            # k=0: Z_{-1} empty, C_0 = W_0 \ Z_0
c=0
for k in range(1,t+2):
    m=len(W[1-c])                                        # sites v of W_k, bit i of the previous class, become bits of the new current class
    for i in range(m):
        h=((N[c]>>i)&1).astype(bool)[:,None]             # is v a neighbour of Z_{k-1}
        g=f.reshape(f.shape[0],-1,2,1<<i); o0=g[:,:,0].copy(); o1=g[:,:,1].copy(); H=h[:,:,None]
        both=np.minimum(o0,o1)
        g[:,:,1]=np.where(H,both,o1); g[:,:,0]=np.where(H,both+1,np.minimum(o0,o1+1))
        np.minimum(f,INF,out=f)
    f=f.T.copy(); c=1-c                                   # now [Z_k][Z_{k-1}]
    P=[p0,p1]; size=P[c][:,None]+P[1-c][None,:]; best=int(f[size<=n1].min())
    print(f'{a}x{b} n={k}{" (=t)" if k==t else ""}: smallest cut over all V = {best}, needed {n0}: {"tileable for every V" if best>=n0 else "some V untileable"} ({time.time()-t0:.0f}s)',flush=True)
