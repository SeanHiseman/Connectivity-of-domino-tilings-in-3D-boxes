"""Compare three_min.py against real moves. Run python check_three_min.py."""
from collections import Counter
import landscape as ls
import three_min


def compare(a,b):
    n,pos,idx,squares,hexes = ls.setup(a,b,3)
    edges,_,positive,negative,check,_ = three_min.prepare(a,b)

    def key(t):
        vertical = lower = horizontal_x = 0
        for i,j in enumerate(t):
            if i < j:
                vertical += j-i == a*b
                lower += j-i == a*b and i<a*b
                horizontal_x += j-i == 1
        return -vertical,lower,horizontal_x

    def survives(t,w):
        k = key(t)
        flips = [u for _,u in ls.moves(t,squares,[])]
        if any(key(u)<k for u in flips):
            return False
        for u in flips:
            if any(key(v)[:2]<k[:2] for _,v in ls.moves(u,squares,[])):
                return False
        return all(ls.twist4(v,pos)>w for u in [t]+flips for _,v in ls.moves(u,[],hexes))

    surviving = Counter()
    for t in ls.tilings(a,b,3):
        selected = [edges[i,j] for i,j in enumerate(t) if i<j]
        mask = sum(selected)
        w = ls.twist4(t,pos)
        assert sum((positive[e]&mask).bit_count()-(negative[e]&mask).bit_count()
                   for e in selected) == w
        allowed = not any(mask & m == m for e in selected for m in check[e])
        assert survives(t,w) == allowed
        if allowed:
            surviving[w//4] += 1
    print('brute force',a,b,surviving,flush=True)
    assert three_min.run(a,b) == (sum(surviving.values()),max(surviving))


def example():
    _,pos,_,squares,hexes = ls.setup(3,6,3)
    t = bytes.fromhex('1213140616170308070a090e1e1f0b2122230001022704052a1c2c2d'
                      '192f0c0d320f1011252429152b2618281a1b311d332e20303534')
    assert len(t) == len(pos) and all(t[j]==i and sum(abs(x-y) for x,y in zip(pos[i],pos[j]))==1
                                     for i,j in enumerate(t))
    assert sum(j-i==18 for i,j in enumerate(t)) == 16 and ls.twist4(t,pos)==4
    assert all(ls.twist4(u,pos)==8 for _,u in ls.moves(t,[],hexes))
    for _,u in ls.moves(t,squares,[]):
        for _,v in ls.moves(u,[],hexes):
            if ls.twist4(v,pos)==0:
                print('3x6x3 flip then down-trit, changed indices',
                      [i for i in range(54) if t[i]!=u[i]],[i for i in range(54) if u[i]!=v[i]])
                return
    raise AssertionError('no exit after one flip')


if __name__ == '__main__':
    example()
    compare(2,4)
    compare(3,4)
