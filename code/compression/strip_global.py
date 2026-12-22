"""The strip theorem of COMPRESSION.md, checked whole for 2 x b, 2 <= b <= 14: with only the six rules, is there a tiling no rule lowers with a horizontal domino on top?
Needs python-sat; solver answers without proofs."""
import itertools
from collections import defaultdict
from pysat.solvers import Solver
from strip import Base, six
for b in range(2,15):
    t=(b+1)//2
    for n in (t,t+1):
        B=Base(2,b,n,1); at=defaultdict(list); w={}
        for v,(p,q) in B.dom.items(): at[p].append(v); at[q].append(v); w[v]=(0,0) if p[2]!=q[2] else (0,p[2]+1) if p[0]!=q[0] else (p[2]+1,0)
        cl=[at[c] for c in B.cells if c[2]<n-1]+[[-p,-q] for c in B.cells for p,q in itertools.combinations(at[c],2)]+[[v for v in B.hor if B.dom[v][0][2]==n-1]]
        for A,C in six(B):
            d=[sum(w[v][i] for v in C)-sum(w[v][i] for v in A) for i in (0,1)]; assert d<[0,0]; cl.append([-v for v in A])
        with Solver(name='cadical195',bootstrap_with=cl) as s: r=s.solve()
        print(f'2x{b} n={n}: tiling that no rule lowers, top floor not idle: '+('exists' if r else 'none')+(' (n=t)' if n==t else ' (n=t+1)'),end='; ' if n==t else '\n',flush=True)
