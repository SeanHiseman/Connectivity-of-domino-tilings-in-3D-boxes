"""All flip components, three floors. python three.py 4 4"""
from collections import Counter
import sys
import landscape as ls
from count import count


def check(a,b):
    n,pos,idx,squares,hexes = ls.setup(a,b,3)
    forward = [[] for _ in pos]
    edges = {}
    for i,(x,y,z) in enumerate(pos):
        for u,v,w in ((x+1,y,z),(x,y+1,z),(x,y,z+1)):
            if u<a and v<b and w<3:
                j = idx(u,v,w)
                e = 1 << len(edges)
                edges[i,j] = e
                forward[i].append((1<<j,e))

    # Edge bits are in the order in which recursion can choose them.
    # The earliest differing edge determines which neighbour comes first.
    earlier = {e:[] for e in edges.values()}
    for cycle in squares+hexes:
        bits = [edges[min(x,y),max(x,y)] for x,y in zip(cycle,cycle[1:]+cycle[:1])]
        start = bits.index(min(bits))
        late = bits[1-start%2::2]
        earlier[max(late)].append((sum(late),sum(bits),len(bits)==6))

    # Incremental version of landscape.twist4, for pairs with the new edge.
    terms = {}
    horizontal = []
    for (i,j),e in edges.items():
        x,y,z = pos[i]
        u,v,w = pos[j]
        plus = minus = 0
        if z == w:
            dx,dy = (u-x)*(-1)**(x+y+z),(v-y)*(-1)**(x+y+z)
            sites = {(x,y),(u,v)}
            for r,s,h,p,f in horizontal:
                if z > h and sites & p:
                    det = dx*s-dy*r
                    if det == 1:
                        plus |= f
                    if det == -1:
                        minus |= f
            horizontal.append((dx,dy,z,sites,e))
        terms[e] = plus,minus

    seen, parent, tw = {}, [], []
    exits, active = set(), []
    def root(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    def visit(t,w):
        assert w%4 == 0
        here = None
        out = False
        for mask,trit in active:
            c = root(seen[t^mask])
            if trit:
                assert abs(tw[c]-w) == 4
                if abs(tw[c]) > abs(w):
                    exits.add(c)
                else:
                    out = True
            else:
                assert tw[c] == w
                if here is None:
                    here = c
                else:
                    parent[c] = here
        if here is None:
            here = len(parent)
            parent.append(here)
            tw.append(w)
        seen[t] = here
        if out:
            exits.add(here)

    def rec(free,t,w):
        if not free:
            visit(t,w)
            return
        first = free & -free
        k = len(active)
        for bit,e in forward[first.bit_length()-1]:
            if free & bit:
                u = t | e
                for required,mask,trit in earlier[e]:
                    if u & required == required:
                        active.append((mask,trit))
                p,m = terms[e]
                rec(free^first^bit,u,w+(p&t).bit_count()-(m&t).bit_count())
                del active[k:]

    rec((1<<n)-1,0,0)
    assert len(seen) == count(3,a,b)
    components = {root(i) for i in range(len(parent))}
    reached = {root(i) for i in exits}
    bad = [i for i in components if tw[i] and i not in reached]
    print(a,b,len(seen),len(components),Counter(tw[i]//4 for i in components),len(bad),'failures')
    assert not bad


if __name__ == '__main__':
    check(*map(int,sys.argv[1:]))
