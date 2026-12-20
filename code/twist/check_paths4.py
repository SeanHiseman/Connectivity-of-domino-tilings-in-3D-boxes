"""Constructive replay for the one-path lemma, using only landscape moves."""
from collections import Counter, defaultdict
import sys

import landscape as ls
from paths4 import projections, score, trits


def tiling(a,b,slabs):
    s = a*b
    t = bytearray(4*s)
    def pair(i,j):
        t[i],t[j] = j,i
    for (paths,cycles),z in zip(slabs,(0,3)):
        for i in range(s):
            pair(i+z*s,i+(1 if z==0 else 2)*s)
        for walk in paths+[c+[c[0]] for c in cycles]:
            for i,(p,q) in enumerate(zip(walk,walk[1:])):
                h = s*(i%2 if z==0 else 3-i%2)
                pair(h+p,h+q)
    for p in slabs[0][0]:
        for h in (p[0],p[-1]):
            pair(s+h,2*s+h)
    assert all(t[j]==i and i!=j for i,j in enumerate(t))
    return bytes(t)


def strip(w,occupied):
    # Find a straight run between two turns of the same sense.
    steps = [v-u for u,v in zip(w,w[1:])]
    turns = [i for i in range(1,len(steps)) if steps[i]!=steps[i-1]]
    for i,j in zip(turns,turns[1:]):
        if steps[i-1]==-steps[j] and all(w[k]+steps[j] not in occupied for k in range(i+1,j)):
            return w[i-1:j+2]


def monotone(w,a):
    i,j = w[0],w[-1]
    return len(w)-1==abs(i%a-j%a)+abs(i//a-j//a)


class Replay:
    def __init__(self,a,b):
        self.a,self.s = a,a*b
        _,_,_,sq,hx = ls.setup(a,b,4)
        self.square = {frozenset(c):c for c in sq}
        self.hexes = defaultdict(list)
        for c in hx:
            self.hexes[min(c)//self.s,frozenset(i%self.s for i in c)].append(c)

    def flip(self,*sites):
        c = self.square[frozenset(sites)]
        (_,self.t), = ls.moves(self.t,[c],[])

    def vertical(self,z,p,q):
        i,j = p+z*self.s,q+z*self.s
        self.flip(i,j,i+self.s,j+self.s)

    def corner(self,z,u,v,w):
        q = u+w-v
        hx = self.hexes[z,frozenset((q,u,v,w))]
        self.t, = [t for mv,t in trits(self.t,hx) if mv==(z,q,v)]
        self.nt += 1
        return q

    def swap(self,z,w):
        # Move the single step across the two equal steps.
        if w[1]-w[0]==w[2]-w[1]:
            return self.swap(z,w[::-1])[::-1]
        a,b,c,d = w
        assert c-b==d-c and b-a!=c-b
        e,f = a+c-b,a+d-b
        h = self.s*(z if self.t[a+z*self.s]==b+z*self.s else z+1)
        self.vertical(z,e,f)
        self.flip(h+c,h+d,h+e,h+f)
        self.flip(h+a,h+b,h+c,h+e)
        self.vertical(z,b,c)
        return [a,e,f,d]

    def shorten(self,z,w):
        while len(w)>=6:
            w = self.swap(z,w[:4])[2:]+w[4:]
        if len(w)==5:
            w = [self.corner(z,*w[:3])]+w[2:]
        a,b,c,d = w
        h = self.s*(z if self.t[a+z*self.s]==b+z*self.s else z+1)
        self.flip(h+a,h+b,h+c,h+d)
        self.vertical(z,b,c)

    def pair(self,t,p,q):
        self.t,self.nt = t,0
        old = score(t,self.a)[:2]
        for z,w in ((0,p),(2,q)):
            u = strip(w,set(w))
            if u:
                self.shorten(z,u)
                assert score(self.t,self.a)[:2]==(old[0],old[1]-2)
                return 'strip',len(u)-3,self.nt
            assert monotone(w,self.a)

        x = min((abs(p[-1]%self.a-p[0]%self.a),1),(abs(p[-1]//self.a-p[0]//self.a),self.a))[1]
        def is_x(w,i):
            return abs(w[i+1]-w[i])==x
        def r(w):
            return sum(is_x(w,i) for i in range(0,len(w)-1,2))
        (v,z),(w,k) = sorted([(p[:],0),(q[:],2)],key=lambda pair:r(pair[0]))
        if r(v)==0<r(w):
            i = next(i for i in range(1,len(v)-1,2) if is_x(v,i))
            v[i] = self.corner(z,*v[i-1:i+2])
            assert r(v)==1
        same = r(v)==r(w)
        for path,gap,front in ((v,z,True),(w,k,same)):
            while True:
                for i in range(len(path)-3):
                    if is_x(path,i)!=front and is_x(path,i+2)==front:
                        path[i:i+4] = self.swap(gap,path[i:i+4])
                        break
                else:
                    break
        assert v==w if same else not set(v[1:-1])&set(w[1:-1])
        for i,j in zip(v[1::2],v[2::2]):
            if not same:
                self.vertical(k,i,j)
            self.vertical(1,i,j)
        for i,j in zip(v[::2],v[1::2]):
            self.vertical(1,i,j)
        assert score(self.t,self.a)[0]==old[0]-2
        return 'sort',same,self.nt


def paths(a,b):
    # All simple paths starting on even sites, pruning a three-side square.
    nb = [[j for j in range(a*b) if abs(i%a-j%a)+abs(i//a-j//a)==1] for i in range(a*b)]
    def visit(w):
        if len(w)%2==0 and w[0] not in nb[w[-1]]:
            yield w
        for q in nb[w[-1]]:
            if q not in w and (len(w)<3 or q not in nb[w[-3]]):
                yield from visit(w+[q])
    for i in range(a*b):
        if (i%a+i//a)%2==0:
            yield from visit([i])


def verify(a,b):
    board = Replay(a,b)
    groups = defaultdict(list)
    hist = Counter()
    for p in paths(a,b):
        assert monotone(p,a) or strip(p,set(p))
        groups[p[0],p[-1]].append(p)
    for group in groups.values():
        for p in group:
            for q in group:
                slabs = [([p],[]),([q],[])]
                t = tiling(a,b,slabs)
                assert list(projections(t,a))==slabs
                hist[board.pair(t,p,q)] += 1
    print(a,b,sum(map(len,groups.values())),sum(hist.values()),hist,flush=True)


if __name__ == '__main__':
    if len(sys.argv)>1:
        a,b = map(int,sys.argv[1:])
        print(a,b,Counter('monotone' if monotone(w,a) else len(strip(w,set(w)))-3 for w in paths(a,b)))
    else:
        for a,b in ((2,3),(3,4),(3,5),(3,6),(4,4),(4,5)):
            verify(a,b)
