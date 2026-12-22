"""Separate check of the height certificate; shares no code with certificate.py.
(A) On random tilings of Q_{k+1}(V) (WITH moves, any V):  sum_c L(c) d(c) >= sum_c L(c) cap(c) + 2(a-1),  d = dominoes inside the cube (z>=1) or
    bottom plate (z=0) counted literally from cells, cap = 2 or 1.  L comes from the wave recursion L[z-1] = L[z](y+1)+L[z](y-1)-L[z+1], L[k+1] = -L[k].
(B) The steps of the proof, as identities of integer sequences: L >= 0; the x-step sums E >= 0; the gain of column x is 2.   usage: tilings.py A|B seconds seed"""
import sys, random, time
def top(a,b):
    k = -(-b//2); G = [[0]*(b+1) for _ in range(a+1)]; h = {k-1:1,k:2 if b%2 == 0 else 1}
    if b%2 == 0: h[k+1] = 1
    col = [[0]*(b+1),[h.get(y,0) if 0 < y < b else 0 for y in range(b+1)]]
    while len(col) <= a//2: p,q = col[-1],col[-2]; col.append([0]+[p[y-1]+p[y+1]-q[y] for y in range(1,b)]+[0])
    return k,[col[min(x,a-x)] for x in range(a+1)]
def layers(a,b):
    k,g = top(a,b); L = {k+1:[[-v for v in r] for r in g],k:g}
    for z in range(k,0,-1): L[z-1] = [[0]+[L[z][x][y-1]+L[z][x][y+1]-L[z+1][x][y] for y in range(1,b)]+[0] for x in range(a+1)]
    return k,L
mode,sec,seed = sys.argv[1],float(sys.argv[2]),int(sys.argv[3]); random.seed(seed); t0 = time.time()
if mode == 'A':
    runs = worst = 0; least = 10**9; sizes = set(); fz = 0
    while time.time()-t0 < sec:
        a = random.randint(2,9); b = random.randint(a,11); k,L = layers(a,b); n = k+1; T = {}; sizes.add((a,b)); I = lambda c: 0 <= c[0] < a and 0 <= c[1] < b and 0 <= c[2] < n
        for x in range(a):
            for y in range(b):
                for z in range(0,n-1,2): T[x,y,z] = (x,y,z+1); T[x,y,z+1] = (x,y,z)
        low = random.random() < .7                                # bias: refuse most moves that raise the weighted count
        val = lambda v: sum(L[v[2]][v[0]][v[1]]*(all(v[i]-1 <= q[i] <= v[i] for i in range(3))) for q in ())
        ad = lambda c,i,s=1: tuple(v+s*(j == i) for j,v in enumerate(c))
        def score():
            s = 0
            for c,d in T.items():
                if c < d:
                    i = [j for j in range(3) if c[j] != d[j]][0]; o = [j for j in range(3) if j != i]
                    for e in (0,1):
                        for f in (0,1):
                            v = list(d); v[o[0]] = c[o[0]]+e; v[o[1]] = c[o[1]]+f
                            if v[2] <= k and 0 < v[0] < a and 0 < v[1] < b: s += L[v[2]][v[0]][v[1]]
            return s
        need = 2*sum(v for z in range(1,k+1) for r in L[z] for v in r)+sum(map(sum,L[0]))+2*(a-1); cur = score(); assert cur >= need,(a,b); least = min(least,cur-need); runs += 1
        for _ in range(4000):
            c = (random.randrange(a),random.randrange(b),random.randrange(n)); i,j = random.sample(range(3),2); c2,c3 = ad(c,i),ad(c,j); c4 = ad(c2,j); old = None
            if I(c4) and T.get(c) == c2 and T.get(c3) == c4: old = [(c,c2),(c3,c4)]; new = [(c,c3),(c2,c4)]
            elif c[2] == n-1 and I(c2) and i < 2 and c not in T and c2 not in T: old = []; new = [(c,c2)]
            elif c[2] == n-1 and c in T and T[c][2] == n-1 and random.random() < .5: old = [(c,T[c])]; new = []
            if old is None: continue
            for p,q in old: del T[p],T[q]
            for p,q in new: T[p] = q; T[q] = p
            s = score() if low or _%40 == 0 else None
            if s is not None:
                assert s >= need,(a,b,T); least = min(least,s-need); runs += 1
                if low and s > cur and random.random() < .93:
                    for p,q in new: del T[p],T[q]
                    for p,q in old: T[p] = q; T[q] = p
                    continue
                cur = s
    print(f'A seed {seed}: {runs} tilings on {len(sizes)} bases, inequality never violated, least surplus {least}')
else:
    cnt = 0; b = 1
    while time.time()-t0 < sec and b < 400:
        b += 1
        for a in {2,3,b-1,b,random.randint(2,b),random.randint(2,b)}:
            if not 2 <= a <= b: continue
            k,L = layers(a,b); cnt += 1; assert all(v >= 0 for z in range(k+1) for r in L[z] for v in r),(a,b,'neg')
            for x in range(1,a):                               # x-step: alternating sums of S_y L - S_x L over two neighbouring rows
                D = [0]*(b+1)
                for z in range(k,0,-1):
                    D = [0]+[L[z][x][y-1]+L[z][x][y+1]-L[z][x-1][y]-L[z][x+1][y]-D[y] for y in range(1,b)]+[0]; assert all(D[y]+D[y+1] >= 0 for y in range(b)),(a,b,x,z)
                alt = sum((-1)**(z-1)*2*sum(L[z][x]) for z in range(1,k+1))-sum(L[0][x]); assert alt == 2,(a,b,x,alt)
    print(f'B: proof steps hold on {cnt} bases, b up to {b}')
