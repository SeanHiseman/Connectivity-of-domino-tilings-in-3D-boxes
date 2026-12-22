"""Exhaustive check of Lemma 4 of TILEABLE.md.  Needs numpy.
Grid a x b (2<=a<=b), classes by (x+y)%2, class 0 contains the corner (0,0).  Z in one class, Z' = other class minus N(Z).
b_k = number of sites with x+y<=k, x+y=k mod 2.   d_k = b_{k+1}-b_k.
Claim (k<=t-1, |Z|,|Z'|>=b_k):  |N(Z)|-|Z| >= d_k, where
  even x any      : Z in either class
  odd x odd       : Z in class 0 for even k, in class 1 for odd k
  a odd, b even   : may fail by exactly 1, only for odd k; then on every even column x Z is an initial segment from the
                    end of the column that lies in Z's class, and neither Z nor Z' misses the column (Z^x nonempty, Z'^x nonempty)
usage: lemma4.py AxB ..."""
import sys, numpy as np
def run(a,b):
    P=[(x,y) for y in range(b) for x in range(a)]; t=(a+b-1)//2
    cl=[[p for p in P if sum(p)%2==c] for c in (0,1)]
    lev=[sum(1 for p in P if sum(p)==l) for l in range(a+b)]
    B=[sum(lev[j] for j in range(k%2,k+1,2)) for k in range(t+1)]
    assert B[t]+(B[t-1] if t else 0) > a*b//2 >= (B[t-1]+(B[t-2] if t>1 else 0)), 'ball sizes'
    out=[]
    for c in (0,1):
        A,O=cl[c],cl[1-c]; io={p:i for i,p in enumerate(O)}
        nb=[sum(1<<io[q] for q in ((x+1,y),(x-1,y),(x,y+1),(x,y-1)) if q in io) for x,y in A]
        N=np.zeros(1,dtype=np.int64)
        for m in nb: N=np.concatenate([N,N|m])
        pc=lambda v:np.array([bin(i).count('1') for i in range(1<<16)],dtype=np.int16)[v&65535]+np.array([bin(i).count('1') for i in range(1<<16)],dtype=np.int16)[v>>16]
        z=pc(np.arange(len(N))); g=pc(N)-z; zz=len(O)-pc(N)
        for k in range(t):
            if a*b%2 and c!=k%2: continue
            d=B[k+1]-B[k]; bad=np.nonzero((z>=B[k])&(zz>=B[k])&(g<d))[0]
            if len(bad)==0: continue
            ok = a%2==1 and b%2==0 and k%2==1 and (g[bad]==d-1).all() and d==(a+1)//2
            if ok:
                for i in bad:
                    Z={A[j] for j in range(len(A)) if i>>j&1}; Zp={O[j] for j in range(len(O)) if not N[i]>>j&1}
                    for x in range(0,a,2):
                        ys=[y for y in range(b) if (x+y)%2==c]
                        if c==1: ys=ys[::-1]           # class 1 owns the end y=b-1 of an even column (b even)
                        m=sum((x,y) in Z for y in ys)
                        if not(m>0 and all((x,y) in Z for y in ys[:m]) and any((x,y) in Zp for y in range(b))): ok=False
            out.append((c,k,len(bad),'cheap, as described' if ok else 'VIOLATION'))
    print(f'{a}x{b} t={t} b={B}: exceptions {out}',flush=True)
for q in sys.argv[1:]: run(*map(int,q.split('x')))
