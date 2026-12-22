"""Explicit certificate:  a move-free tiling of Q_n(V) over an a x b base, 2 <= a <= b, has n <= k := ceil(b/2).   Exact integers, no solver.
Suppose n = k+1.  h on y = 0..b, odd about 0 and b:  h = 1 at k-1,k (b = 2k-1);  h = 1,2,1 at k-1,k,k+1 (b = 2k);  zero at 0 and b.
 m(x) = min(x,a-x);   g(x,y) = h(y-m+1)+h(y-m+3)+...+h(y+m-1);   L_z(x,y) = sum_{|i| <= k-z} g(x,y+i),  z = 0..k.
 s_z(p) = sum of L_z at the 4 corners of p;  P_{k+1} = 0,  P_z = s_z - P_{z+1}.
Checks: (1) L >= 0, L = 0 for x in {0,a} or y in {0,b};  (2) for each horizontal domino pp' on floor z with inner vertices v,v':
 P_z(p)+P_z(p') <= sum over v,v' of L_{z-1}+L_z  (L_{k+1} := 0);  verticals hold with equality;  (3) sum of all P > 2 sum_{z>=1} L_z + sum L_0.
usage: certificate.py bmin bmax"""
import sys
def odd(h,b,y):                                     # odd extension about 0 and b, period 2b
    y %= 2*b; return h[y] if y <= b else -h[2*b-y]
def weights(a,b):
    k = (b+1)//2; h = [0]*(b+1)
    for y,v in (((k-1,1),(k,1)) if b%2 else ((k-1,1),(k,2),(k+1,1))): h[y] += v
    h[0] = h[b] = 0; col = {}
    for m in range(a//2+1):
        g = [sum(odd(h,b,y+i) for i in range(1-m,m,2)) for y in range(b+1)]; L = [None]*(k+1); L[k] = g
        for z in range(k-1,-1,-1): j = k-z; L[z] = [L[z+1][y]+odd(g,b,y+j)+odd(g,b,y-j) for y in range(b+1)]
        col[m] = L
    return k,[[col[min(x,a-x)][z] for x in range(a+1)] for z in range(k+1)]
def cert(a,b):
    k,L = weights(a,b)
    if any(v < 0 for g in L for r in g for v in r): return 'negative weight'
    if any(any(g[0]) or any(g[a]) or any(r[0] or r[b] for r in g) for g in L): return 'boundary'
    s = [[[g[x][y]+g[x+1][y]+g[x][y+1]+g[x+1][y+1] for y in range(b)] for x in range(a)] for g in L]; nxt = [[0]*b for _ in range(a)]; tot = 0; Z = [[0]*(b+1) for _ in range(a+1)]
    for z in range(k+1,0,-1):
        P = nxt if z == k+1 else [[s[z][x][y]-nxt[x][y] for y in range(b)] for x in range(a)]; U,D = L[z] if z <= k else Z,L[z-1]
        for x in range(a):
            for y in range(b):
                if x+1 < a and P[x][y]+P[x+1][y] > U[x+1][y]+U[x+1][y+1]+D[x+1][y]+D[x+1][y+1]: return f'x floor {z} cell {x},{y}'
                if y+1 < b and P[x][y]+P[x][y+1] > U[x][y+1]+U[x+1][y+1]+D[x][y+1]+D[x+1][y+1]: return f'y floor {z} cell {x},{y}'
        tot += sum(map(sum,P)); nxt = P
    d = tot-2*sum(v for g in L[1:] for r in g for v in r)-sum(map(sum,L[0])); return d if d > 0 else f'gain {d}'
if __name__ == '__main__':
    lo,hi = int(sys.argv[1]),int(sys.argv[2]); R = {(a,b):cert(a,b) for b in range(lo,hi+1) for a in range(2,b+1)}; bad = {k:v for k,v in R.items() if not isinstance(v,int)}
    print(f'b = {lo}..{hi}, 2 <= a <= b: {len(R)} bases, fails {len(bad)}',dict(list(bad.items())[:8]),flush=True)
    if lo < 9: print({k:v for k,v in R.items() if k[1] <= 10})
