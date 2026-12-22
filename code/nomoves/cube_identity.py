"""Cube identity with boundary cubes.  Slab = two floors over a x b, M = vertical dominoes, HU,HW = holes.  For ANY u on the grid vertices,
 2w(M)-w(HU)-w(HW) = sum_v u(v)(d(v)-c(v)/2) - sum_horizontal delta,  c = base cells at v (4, 2 or 1), w(p) = mean of u over the corners of p,
 delta = -(second differences of u along the domino at its two inner vertices)/4.
(1) random check, exact fractions.  (2) every slab (all holes) on small bases: no flip, no trit => 2|M|-|HU|-|HW| <= (corners in M) - 2."""
import random, itertools, sys                              # usage: cube_identity.py id   or   cube_identity.py AxB
from fractions import Fraction as F
def ident(rounds):
    random.seed(7); bad = 0
    for _ in range(rounds):
        a,b = random.randint(2,8),random.randint(2,8); free = {(x,y,l) for x in range(a) for y in range(b) for l in (0,1)}; D = []; o = list(free); random.shuffle(o)
        for c in o:
            if c in free and random.random() < .93:
                n = [d for i in range(3) for s in (1,-1) for d in [tuple(v+s*(j == i) for j,v in enumerate(c))] if d in free]
                if n: d = random.choice(n); free -= {c,d}; D.append(tuple(sorted((c,d))))
        V = [(x,y) for x in range(a+1) for y in range(b+1)]; u = {v:F(random.randint(-9,9)) for v in V}
        w = lambda c: (u[c[0],c[1]]+u[c[0]+1,c[1]]+u[c[0],c[1]+1]+u[c[0]+1,c[1]+1])/4; inside = lambda v,p: 0 <= v[0]-p[0] <= 1 and 0 <= v[1]-p[1] <= 1
        lhs = -sum(w(c) for c in free)+2*sum(w(c) for c,e in D if c[2] != e[2]); rhs = F(0)
        for v in V: rhs += u[v]*(sum(inside(v,c) and inside(v,e) for c,e in D)-F((1 if v[0] in (0,a) else 2)*(1 if v[1] in (0,b) else 2),2))
        for c,e in D:
            if c[0] != e[0]: rhs += sum(u[c[0]+2,y]+u[c[0],y]-2*u[c[0]+1,y] for y in (c[1],c[1]+1))/4
            elif c[1] != e[1]: rhs += sum(u[x,c[1]+2]+u[x,c[1]]-2*u[x,c[1]+1] for x in (c[0],c[0]+1))/4
        bad += lhs != rhs
    print('identity failures',bad,'of',rounds)
def frozen(a,b):
    S = [(x,y,l) for l in (0,1) for y in range(b) for x in range(a)]; N = tot = 0; worst = {}; part = {}
    ax = lambda c,d: 0 if c[0] != d[0] else 1 if c[1] != d[1] else 2; add = lambda c,i,s=1: tuple(v+s*(j == i) for j,v in enumerate(c))
    def ok_flip(c,d):                                   # no parallel neighbour already placed
        i = ax(c,d)
        return not any(part.get(add(c,j,s)) == add(d,j,s) for j in range(3) if j != i for s in (1,-1))
    def trit():
        for x in range(a-1):
            for y in range(b-1):
                for o in ((x,y,0),(x+1,y,0),(x,y+1,0),(x+1,y+1,0)):
                    q = (2*x+1-o[0],2*y+1-o[1],1); C = [(x+i,y+j,l) for i in (0,1) for j in (0,1) for l in (0,1)]; C.remove(o); C.remove(q)
                    if all(part.get(c) in C for c in C): return True
        return False
    def go(k):
        nonlocal N
        while k < len(S) and S[k] in part: k += 1
        if k == len(S):
            if trit(): return
            N += 1; m = [c for c in S[:a*b] if part[c] and part[c][2] == 1]; h = sum(v is None for v in part.values()); cor = sum(c[0] in (0,a-1) and c[1] in (0,b-1) for c in m)
            worst[cor] = max(worst.get(cor,-99),2*len(m)-h); return
        c = S[k]; part[c] = None; go(k+1); del part[c]
        for i in range(3):
            d = add(c,i)
            if d[0] < a and d[1] < b and d[2] < 2 and d not in part and ok_flip(c,d):
                part[c] = d; part[d] = c; go(k+1); del part[c],part[d]
    go(0); print(f'{a}x{b}: {N} move-free slabs; largest 2|M|-|HU|-|HW| by number of corners in M: {dict(sorted(worst.items()))}; bound corners-2 holds: {all(v <= c-2 for c,v in worst.items())}',flush=True)
if sys.argv[1] == 'id': ident(4000)
else: frozen(*map(int,sys.argv[1].split('x')))
