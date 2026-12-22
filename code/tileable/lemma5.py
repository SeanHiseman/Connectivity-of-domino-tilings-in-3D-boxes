"""Exhaustive check of Lemma 5 of TILEABLE.md.  Needs numpy.  a odd, b even, k even with d_{k+1}=(a+1)/2, k<=t-2.  Z in class 0, T = class-1 sites of row b-1.
Claim: |Z|>=b_k and |class 1 minus (N(Z)+T)|>=b_k  =>  |N(Z)+T| - |Z| >= (a+1)/2.   usage: lemma5.py AxB ..."""
import sys, numpy as np
for q in sys.argv[1:]:
    a,b=map(int,q.split('x')); t=(a+b-1)//2; P=[(x,y) for y in range(b) for x in range(a)]
    L=[sum(1 for p in P if sum(p)==l) for l in range(a+b)]; B=[sum(L[j] for j in range(k%2,k+1,2)) for k in range(t+2)]
    A=[p for p in P if sum(p)%2==0]; O=[p for p in P if sum(p)%2]; io={p:i for i,p in enumerate(O)}
    N=np.array([sum(1<<io[p] for p in O if p[1]==b-1)],dtype=np.int64); z=np.zeros(1,dtype=np.int64)
    for x,y in A:
        m=sum(1<<io[r] for r in ((x+1,y),(x-1,y),(x,y+1),(x,y-1)) if r in io); N=np.concatenate([N,N|m]); z=np.concatenate([z,z+1])
    c=np.array([bin(i).count('1') for i in range(1<<16)]); y=c[N&65535]+c[N>>16]
    ks=[k for k in range(0,t-1,2) if B[k+2]-B[k+1]==(a+1)//2]
    print(q,'k tested',ks,'cases',[int(((z>=B[k])&(len(O)-y>=B[k])).sum()) for k in ks],'violations',[int(((z>=B[k])&(len(O)-y>=B[k])&(y-z<(a+1)//2)).sum()) for k in ks],flush=True)
