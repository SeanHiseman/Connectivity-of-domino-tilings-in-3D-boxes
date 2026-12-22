"""Second formula, sharing no code with encode.py: a tiling of a x b x n minus some top cells, with exactly one horizontal domino on top (edge e), avoiding every pattern placement
that lowers Phi.  Needs python-sat.  Writes no proof.  usage: check_formula.py patterns/6x6x6.txt i/k cadical195 a,b,n ...   (jobs = all (base, edge) pairs)"""
import sys, itertools, time
from pysat.solvers import Solver
def sym(k,x,y):
    if k&1: x=-x
    if k&2: y=-y
    return (y,x) if k&4 else (x,y)
def build(a,b,n,L):
    cells=list(itertools.product(range(a),range(b),range(n))); num={}
    for c in cells:
        for i in range(3):
            d=tuple(c[j]+(i==j) for j in range(3))
            if d[0]<a and d[1]<b and d[2]<n: num[c,d]=len(num)+1
    at={c:[] for c in cells}
    for (c,d),v in num.items(): at[c].append(v); at[d].append(v)
    cl=[at[c] for c in cells if c[2]<n-1]+[[-p,-q] for c in cells for p,q in itertools.combinations(at[c],2)]
    seen=set()
    for dp,dn,pat in L:
        raw=[((*p,z),(*q,w)) for p,q,z,w in pat]
        for k in range(8):
            im=[tuple((*sym(k,c[0],c[1]),c[2]) for c in d) for d in raw]; f=[c for d in im for c in d]
            lo=[min(c[i] for c in f) for i in range(3)]; hi=[max(c[i] for c in f) for i in range(3)]
            for s in itertools.product(range(-lo[0],a-hi[0]),range(-lo[1],b-hi[1]),range(-lo[2],n-hi[2])):
                if dp+s[2]*dn<0:
                    seen.add(tuple(sorted(-num[tuple(sorted(tuple(c[i]+s[i] for i in range(3)) for c in d))] for d in im)))
    return num,cl+[list(c) for c in seen]
def orbits(a,b):
    E=[((x,y),(x+1,y)) for x in range(a-1) for y in range(b)]+[((x,y),(x,y+1)) for x in range(a) for y in range(b-1)]; out=[]; done=set()
    for e in E:
        if e in done: continue
        out.append(e)
        for k in range(8 if a==b else 4):
            pts=[sym(k,2*p[0]-a+1,2*p[1]-b+1) for p in e]; done.add(tuple(sorted(((x+a-1)//2,(y+b-1)//2) for x,y in pts)))
    return out
if __name__=='__main__':
    L=[eval(l) for l in open(sys.argv[1])]; i,k=map(int,sys.argv[2].split('/')); jobs=[(tuple(map(int,q.split(','))),e) for q in sys.argv[4:] for e in orbits(*map(int,q.split(',')[:2]))]; memo={}
    for (a,b,n),e in jobs[i::k]:
        if (a,b,n) not in memo: memo={(a,b,n):build(a,b,n,L)}
        num,cl=memo[a,b,n]; t0=time.time()
        tops={d:v for d,v in num.items() if d[0][2]==d[1][2]==n-1}; me=((*e[0],n-1),(*e[1],n-1))
        with Solver(name=sys.argv[3],bootstrap_with=cl+[[v] if d==me else [-v] for d,v in tops.items()]) as s: r=s.solve()
        print(f'{a}x{b} n={n} top {e}: {"SATISFIABLE" if r else "impossible"} ({len(cl)} clauses, {time.time()-t0:.0f}s)',flush=True)
