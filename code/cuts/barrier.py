"""Check a box in which every first flip or trit increases the vertical count."""
from pathlib import Path
from verify_lemma import neighbours, adjacent

steps={'>':1, '<':-1, 'v':12, '^':-12, '+':168, '-':-168}
rows=[r.split() for r in Path('barrier.txt').read_text().splitlines()]
tile=[i+steps[rows[i//12%14][i//168][i%12]] for i in range(504)]


def xyz(i):
    return i%12,i//12%14,i//168


def direct():
    edges={frozenset((xyz(i),xyz(j))) for i,j in enumerate(tile)}
    assert len(edges)==252 and all(adjacent(*e) for e in edges)
    assert all(any(abs(tuple(e)[0][d]-tuple(e)[1][d])==1
                   and max(v[d] for v in e)==k for e in edges)
               for d,n in enumerate((12,14,3)) for k in range(1,n))
    def nz(t):
        return sum(a[2]!=b[2] for a,b in map(tuple,t))
    count=0
    for t in set(neighbours(frozenset(edges))):
        old=edges-t
        if len(old)==3 and len({d for e in old for d,(a,b) in
                               enumerate(zip(*e)) if a!=b})<3:
            continue  # bent or planar, a composition of two flips
        assert nz(t)==nz(edges)+2 and len(old)==2
        assert all(p[2]>0 for e in old for p in e)
        count+=1
    print('verticals', nz(edges), 'legal first moves',count)
    return count


def legal(p):
    if len(p) not in (4,6) or len(set(p))!=len(p):
        return False
    if not all(adjacent(xyz(i),xyz(j)) for i,j in zip(p,p[1:]+p[:1])):
        return False
    if len(p)==6 and any(adjacent(xyz(p[i]),xyz(p[i+3])) for i in range(3)):
        return False
    return any(all(tile[p[i]]==p[(i+1)%len(p)] for i in range(k,len(p),2))
               for k in (0,1))


def first_moves():
    # Trace alternating paths directly, starting at the least numbered site.
    def paths(p):
        if legal(p):
            assert len(p)==4 and all(abs(p[i]-p[i+1])!=168 for i in (0,2))
            assert abs(p[0]-p[-1])==168
            assert min(p)>=168
            yield p
        if len(p)<6:
            for step in steps.values():
                j=p[-1]+step
                if p[0]<j<len(tile) and j not in p and tile[j]>p[0] and tile[j] not in p:
                    yield from paths(p+[j,tile[j]])
    for i,j in enumerate(tile):
        if j>i:
            yield from paths([i,j])


if __name__=='__main__':
    assert all(0<=j<504 and tile[j]==i for i,j in enumerate(tile))
    assert direct()==sum(1 for _ in first_moves())==54
    cycles=Path('barrier-path.txt').read_text().splitlines()
    for line in cycles:
        p=list(map(int,line.split()))
        assert legal(p)
        if tile[p[0]]==p[1]:
            p=p[1:]+p[:1]
        for i,j in zip(p[::2],p[1::2]):
            tile[i],tile[j]=j,i
    assert all(tile[i]<168 for i in range(168))
    print('cut verified after',len(cycles),'moves')
