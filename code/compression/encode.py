"""Formula for a base: tilings with one horizontal top domino that contain no descent pattern.
 cells (x,y,z), 0<=z<n.  One variable per pair of adjacent cells.  Cells with z<n-1 are covered exactly once, top cells at most once.
 Exactly one horizontal domino on the top floor, a given edge e.  Every admissible placement of every pattern is forbidden."""
import itertools
def lines(path): return [eval(l) for l in open(path)]
def base_edges(a,b):
    return [((x,y),(x+1,y)) for y in range(b) for x in range(a-1)]+[((x,y),(x,y+1)) for y in range(b-1) for x in range(a)]
def maps(a,b):
    fs=[lambda x,y:(x,y),lambda x,y:(a-1-x,y),lambda x,y:(x,b-1-y),lambda x,y:(a-1-x,b-1-y)]
    if a==b: fs+=[(lambda f:lambda x,y:f(y,x))(f) for f in fs]
    return fs
def reps(a,b):
    left=set(frozenset(e) for e in base_edges(a,b)); out=[]
    for e in base_edges(a,b):
        if frozenset(e) in left:
            out.append(e)
            for f in maps(a,b): left.discard(frozenset(f(*p) for p in e))
    return out
class Enc:
    def __init__(s,a,b,n):
        s.a,s.b,s.n=a,b,n; s.v={}
        for z in range(n):
            for e in base_edges(a,b): s.v[frozenset((p+(z,)) for p in e)]=len(s.v)+1
        for z in range(n-1):
            for x in range(a):
                for y in range(b): s.v[frozenset(((x,y,z),(x,y,z+1)))]=len(s.v)+1
        s.cl=[]; inc={}
        for d,k in s.v.items():
            for c in d: inc.setdefault(c,[]).append(k)
        for c,l in inc.items():
            if c[2]<n-1: s.cl.append(l)
            s.cl+=[[-i,-j] for i,j in itertools.combinations(l,2)]
        s.top={frozenset(e):s.v[frozenset(p+(n-1,) for p in e)] for e in base_edges(a,b)}
    def topclauses(s,e):
        t=s.top[frozenset(e)]; return [[t]]+[[-k] for k in s.top.values() if k!=t]
    def place(s,dp,dn,pat):
        out=set(); cells=[((*p,z),(*q,w)) for p,q,z,w in pat]
        for swap in (0,1):
            for sx in (1,-1):
                for sy in (1,-1):
                    im=[[((sx*c[1],sy*c[0],c[2]) if swap else (sx*c[0],sy*c[1],c[2])) for c in d] for d in cells]
                    pts=[c for d in im for c in d]; mi=[min(c[i] for c in pts) for i in range(3)]; ma=[max(c[i] for c in pts) for i in range(3)]
                    for dz in range(-mi[2],s.n-ma[2]):
                        if dp+dz*dn>=0: continue      # Phi must still drop at this height
                        for dx in range(-mi[0],s.a-ma[0]):
                            for dy in range(-mi[1],s.b-ma[1]):
                                out.add(frozenset(-s.v[frozenset((c[0]+dx,c[1]+dy,c[2]+dz) for c in d)] for d in im))
        return out
