"""Direct checks of the two counterexamples to the restricted window lemma."""
from verify_lemma import neighbours, tilings, has_cut, adjacent

# Horizontal pairs on each floor, vertical sites, then holes, numbered x+w*y.
CASES = {
    6: (
        [(0,1),(2,3),(4,5),(6,12),(7,8),(9,10),(11,17),(13,19),(14,15),
         (16,22),(18,24),(21,27),(23,29),(25,26),(28,34),(30,36),(32,33),
         (35,41),(37,38),(39,40)],
        [(0,6),(2,8),(3,4),(7,13),(9,15),(10,11),(12,18),(17,23),(21,22),
         (24,25),(27,33),(29,35),(32,38),(34,40),(36,37)],
        [20,31], [1,5,14,16,19,26,28,30,39,41]),
    7: (
        [(0,7),(1,2),(3,4),(5,6),(8,15),(9,10),(11,12),(13,20),(14,21),
         (16,23),(17,18),(19,26),(22,29),(25,32),(27,34),(28,35),(30,31),
         (33,40),(36,37),(38,39),(41,48),(42,43),(44,45),(46,47),(50,51),
         (52,53),(54,55)],
        [(1,8),(3,10),(4,5),(6,13),(7,14),(9,16),(11,18),(15,22),(19,20),
         (21,28),(25,26),(29,30),(32,39),(34,41),(35,42),(37,38),(40,47),
         (43,44),(45,46),(48,55),(51,52),(53,54)],
        [24,49], [0,2,12,17,23,27,31,33,36,50])
}


def window(w):
    bottom, top, vertical, holes = CASES[w]
    n = w*(w+1)
    def site(i,z):
        return (i%w,i//w,z)
    t = frozenset([frozenset((site(i,z),site(j,z))) for z,pairs in
                   enumerate((bottom,top)) for i,j in pairs] +
                  [frozenset((site(i,0),site(i,1))) for i in vertical])
    cells = {site(i,z) for z in (0,1) for i in range(n) if z==0 or i not in holes}
    assert all(len(e)==2 and adjacent(*e) for e in t)
    assert 2*len(t)==len(cells) and frozenset.union(*t)==cells
    assert not any(adjacent(site(i,1),site(j,1)) for i in holes for j in holes)
    cap, = tilings([site(i,2) for i in range(n) if i not in holes])
    connectors = frozenset(frozenset((site(i,1),site(i,2))) for i in holes)
    return t,cap|connectors


def interface(t,w,z):
    return sorted(x+w*y for edge in t for x,y,h in edge
                  if h==z and (x,y,z+1) in edge)


# Cycle vertices numbered x+w*y+w*(w+1)*z. Only the first cycle touches z=2.
PATHS = {
    6: [[61,103,102,108,66,67], [20,62,61,67,25,26], [25,31,73,67]],
    7: [[65,72,73,129,122,121], [16,23,24,80,73,72], [23,24,31,30],
        [22,23,30,29], [16,23,22,78,71,72], [29,30,37,36], [28,29,36,35],
        [22,29,28,84,77,78], [35,36,43,42], [35,42,98,91], [28,35,91,84],
        [42,49,105,98]],
}


def escape(t,w):
    n=w*(w+1)
    for k,cycle in enumerate(PATHS[w]):
        assert len(cycle) in (4,6) and len(set(cycle))==len(cycle)
        assert (max(cycle)>=2*n)==(k==0)
        path=[(i%w,i//w%(w+1),i//n) for i in cycle]
        edges=[frozenset((a,b)) for a,b in zip(path,path[1:]+path[:1])]
        assert all(adjacent(*e) for e in edges)
        assert any(t.issuperset(edges[i::2]) for i in (0,1))
        if len(cycle)==6:
            assert all(sum(adjacent(v,u) for u in path)==2 for v in path)
        t=t.symmetric_difference(edges)
        if k==0:
            shifted=sum(1<<i for i in interface(t,w,1))
            print('new mask',shifted)
    assert has_cut(t,1)
    print('cut after',len(PATHS[w]),'moves')
    return shifted


def seams():
    # This patch includes each seam orientation used by the infinite family.
    start,_=window(7)
    def copy(x,y,z,i,j):
        return (7*i+(6-x if j%2 else x),8*j+y,z)
    patch=frozenset(frozenset(copy(*v,i,j) for v in e) for e in start
                    for i in range(2) for j in range(3))
    holes=[copy(s%7,s//7,1,i,j) for s in CASES[7][-1] for i in range(2) for j in range(3)]
    assert not any(adjacent(a,b) for a in holes for b in holes)
    assert not neighbours(patch)
    print('both seam orientations verified')


if __name__=='__main__':
    seams()
    for w in CASES:
        start,extra=window(w)
        component=[start]
        for t in component:
            assert not has_cut(t,1)
            for u in neighbours(t):
                if u not in component:
                    component.append(u)
        print(w, 'mask', sum(1<<i for i in CASES[w][-1]),'component',len(component),
              'crossings',sorted(interface(t,w,0) for t in component))
        assert len(component)=={6:6,7:1}[w]
        escape(start|extra,w)
