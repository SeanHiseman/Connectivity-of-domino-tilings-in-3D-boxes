"""Check the saved extrema and find the fewest flips after a direct trit, up to four."""
from collections import Counter
import json

from check_paths4 import Replay, monotone, strip, tiling
from check_rings4 import corner
import landscape as ls
from paths4 import category, geometry, location, projections, score, trits


def shape(slab,a):
    p,c = slab
    used = set().union(*p,*c)
    ends = {i for w in p for i in (w[0],w[-1])}
    runs = []
    for w in p+[v+v for v in c]:
        turns = [i for i in range(1,len(w)-1) if w[i+1]-w[i]!=w[i]-w[i-1]]
        for i,j in zip(turns,turns[1:]):
            if w[i-1]-w[i]==w[j+1]-w[j]:
                sites = {w[k]+w[i-1]-w[i] for k in range(i+1,j)}
                runs.append((j-i,sites&used))
    if not runs:
        assert not c and all(monotone(w,a) for w in p)
        return 'monotone'
    shortest = min(k for k,r in runs)
    assert all(not r or r&ends for k,r in runs if k==shortest)
    return 'clear' if any(not r for k,r in runs) else 'blocked'


def depth(t,a,sq,starts):
    old = score(t,a)[:2]
    seen = set(starts)
    todo = [(u,0) for u in starts]
    for u,k in todo:
        if score(u,a)[:2]<old:
            return k
        if k<4:
            for _,v in ls.moves(u,sq,[]):
                if v not in seen:
                    seen.add(v)
                    todo.append((v,k+1))
    raise AssertionError(t)


def verify():
    shapes,flips = Counter(),Counter()
    previous = None
    with open('paths4.jsonl',encoding='utf8') as src:
        for row in map(json.loads,src):
            a,b = row['base']
            if (a,b)!=previous:
                previous = a,b
                board = Replay(a,b)
                _,pos,_,sq,hx = ls.setup(a,b,4)
            t = tiling(a,b,row['slabs'])
            assert all(sum(abs(x-y) for x,y in zip(pos[i],pos[j]))==1 for i,j in enumerate(t))
            slabs = list(projections(t,a))
            assert [list(v) for v in slabs]==row['slabs']
            assert category(slabs,a)==row['case'] and list(score(t,a))==row['score']
            geom = geometry(slabs)
            starts = {(*mv,location(*mv,a,b,geom)):u for mv,u in trits(t,hx)}
            assert set(starts)=={tuple(m[:4]) for m in row['good']+row['bad']}
            if row['case']=='empty':
                continue
            shapes[row['case'],tuple(sorted(shape(s,a) for s in slabs))] += 1
            flips[row['case'],depth(t,a,sq,starts.values())] += 1
            if row['score'][0]!=2:
                continue
            (p,c),(q,d) = slabs
            if not c+d:
                assert board.pair(t,p[0],q[0])[-1]==1
                continue
            board.t,board.nt = t,0
            for z,(paths,cycles) in zip((0,2),slabs):
                used = set().union(*paths,*cycles)
                u = strip(paths[0],used) or (cycles and strip(cycles[0]*2,used))
                if u:
                    board.shorten(z,u)
                    break
            else:
                assert c
                corner(board,p[0],c[0])
            assert board.nt==1 and score(board.t,a)[:2]<score(t,a)[:2]
    print(shapes)
    print(flips)


if __name__ == '__main__':
    verify()
