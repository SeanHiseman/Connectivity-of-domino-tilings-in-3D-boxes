"""Checks the cube identity on random two-layer slabs, exactly (Fractions):
 2w(M)-w(HU)-w(HW) = sum_v u(v)(d(v)-2) - sum_dom delta, w(p) = mean of u at the 4 corners of p, delta = -(second differences of u along the domino)/4.
Also: every cube with d >= 3 admits a flip or trit (all partial tilings of 2x2x2).  usage: cube_cases.py"""
import random, itertools
from fractions import Fraction as F
random.seed(1)
def slab(a,b):
    free = {(x,y,l) for x in range(a) for y in range(b) for l in (0,1)}; D = []; o = list(free); random.shuffle(o)
    for c in o:
        if c in free and random.random() < .93:
            n = [d for i in range(3) for s in (1,-1) for d in [tuple(v+s*(j == i) for j,v in enumerate(c))] if d in free]
            if n: d = random.choice(n); free -= {c,d}; D.append(tuple(sorted((c,d))))
    return D,free
bad = neg = 0
for _ in range(4000):
    a,b = random.randint(2,9),random.randint(2,9); D,H = slab(a,b)
    u = {(x,y): F(random.randint(0,9)) if 0 < x < a and 0 < y < b else F(0) for x in range(-1,a+2) for y in range(-1,b+2)}
    w = lambda x,y: (u[x,y]+u[x+1,y]+u[x,y+1]+u[x+1,y+1])/4
    d = {(x,y):0 for x in range(1,a) for y in range(1,b)}; dl = F(0); gap = -sum(w(x,y) for x,y,l in H)
    for c,e in D:
        for v in d:
            if all(v[0]-1 <= p[0] <= v[0] and v[1]-1 <= p[1] <= v[1] for p in (c,e)): d[v] += 1
        ax = [i for i in range(3) if c[i] != e[i]][0]
        if ax == 2: gap += 2*w(c[0],c[1]); continue
        for v in ([(e[0],c[1]),(e[0],c[1]+1)] if ax == 0 else [(c[0],e[1]),(c[0]+1,e[1])]):
            s = (1,0) if ax == 0 else (0,1); dl -= (u[v[0]+s[0],v[1]+s[1]]+u[v[0]-s[0],v[1]-s[1]]-2*u[v])/4
    bad += gap != sum(u[v]*(d[v]-2) for v in d)-dl
print('identity failures',bad,'of 4000 random slabs')
C = list(itertools.product((0,1),repeat=3)); E = [(p,q) for p in C for q in C if p < q and sum(i != j for i,j in zip(p,q)) == 1]; no = tot = 0
for r in (3,4):
    for S in itertools.combinations(E,r):
        if len({p for e in S for p in e}) < 2*r: continue
        tot += 1; ax = lambda e: [i for i in range(3) if e[0][i] != e[1][i]][0]
        flip = any(ax(e) == ax(f) and sum(i != j for i,j in zip(e[0],f[0])) == 1 for e,f in itertools.combinations(S,2)); left = [c for c in C if all(c not in e for e in S)]
        trit = r == 3 and len({ax(e) for e in S}) == 3 and all(i != j for i,j in zip(*left)); no += not (flip or trit)
print('partial tilings of the cube with >= 3 dominoes:',tot,', without flip or trit:',no)
