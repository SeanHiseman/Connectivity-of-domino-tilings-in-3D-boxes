"""Counts, for Theorem B of TILEABLE.md: balanced patterns at height t, and those with no two adjacent sites.  usage: sparse.py AxB ..."""
import sys, itertools
from math import comb
for q in sys.argv[1:]:
    a,b=map(int,q.split('x')); t=(a+b-1)//2; S=[(x,y) for x in range(a) for y in range(b)]; w0=sum((x+y)%2==0 for x,y in S)
    # R is balanced at height t if |R in W_(t-1)| + |W_t minus R| = |W_0|, with W_k the sites with x+y = k mod 2
    W=[[s for s in S if sum(s)%2==c] for c in (t%2,(t+1)%2)]; need=w0-len(W[0]); sparse=al=0
    near={s:sum(1<<W[1].index(p) for p in W[1] if abs(p[0]-s[0])+abs(p[1]-s[1])==1) for s in W[0]}
    for k in range(len(W[0])+1):
        if 0<=need+k<=len(W[1]): al+=comb(len(W[0]),k)*comb(len(W[1]),need+k)
        for A in itertools.combinations(W[0],k):
            m=0
            for s in A: m|=near[s]
            f=len(W[1])-bin(m).count('1')
            if 0<=need+k<=f: sparse+=comb(f,need+k)
    print(f'{a}x{b}, t = {t}: {al} balanced, {sparse} of them with no two adjacent sites')
