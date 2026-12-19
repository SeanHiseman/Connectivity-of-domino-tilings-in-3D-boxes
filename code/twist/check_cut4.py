"""Cross-check the width-two results with cut4.py and actual landscape moves."""
from collections import Counter, defaultdict

import landscape as ls
from cut4 import crossings, distances, objective, profile
from zigzag import certificate


def zigzag(b):
    path,k = certificate(b)
    _,pos,_,squares,hexes = ls.setup(2,b,4)
    trits = 0
    for t,u in zip(path,path[1:]):
        kind, = [kind for kind,v in ls.moves(t,squares,hexes) if u==v]
        trits += kind=='t'
    assert trits == k == abs(ls.twist4(path[0],pos))//4
    assert crossings(path[0]) == 2 and not crossings(path[-1])
    probes = {path[0]:0}
    stats,edges = profile(2,b,probes)
    r = probes[path[0]]
    size,score = stats[r]
    assert score[0] == 2
    hits = [(d,e) for t,d,e in distances(stats,edges) if t==r]
    assert hits == [(k,k==2)]
    print(b,'size',size,'trits',k)


def corner(b):
    # Rotate the duplex back to the original axes. D, O and X are domino counts.
    _,pos,_,squares,hexes = ls.setup(2,b,4)
    def jewels(t):
        return [pos[i][2] for i in range(0,len(t),2) if t[i]==i+1]
    def outer(t):
        return objective(t,2)[2]

    # Any double can be removed, decreasing D or O or increasing X.
    probes = {t:0 for t in ls.tilings(2,b,4)
              if not any(t[i]+1==t[i+1] for i in range(0,len(t),2))}
    stats,_ = profile(2,b,probes)
    groups = defaultdict(list)
    for t,r in probes.items():
        groups[r].append(t)
    assert set(groups)==set(stats)
    results = Counter()
    for r,group in groups.items():
        if not stats[r][1][0]:
            continue
        key = lambda t: (crossings(t),outer(t),-len(jewels(t)))
        best = min(map(key,group))
        assert best[:2] == stats[r][1][::2] and best[1] > 0
        for z in (0,3):
            def in_band(c):
                return all(abs(pos[i][2]-z)<=1 for i in c)
            sq = list(filter(in_band,squares))
            hx = list(filter(in_band,hexes))
            tops = [t for t in group if key(t)==best and
                    any(abs(i-t[i])==2*b for i,p in enumerate(pos) if p[2]==z)]
            if not tops:
                continue
            moment = lambda t: sum(abs(h-z) for h in jewels(t))
            low = min(map(moment,tops))
            for t in tops:
                if moment(t)!=low:
                    continue
                # Black-box consequence of the proof, allowing either band orientation.
                reach = {u for _,u in ls.moves(t,[],hx)}
                for steps in range(4):
                    if any(crossings(v)==best[0] and outer(v)<=best[1] and
                           len(jewels(v))==2-best[2] for v in reach):
                        results[steps]+=1
                        break
                    reach = {v for u in reach for _,v in ls.moves(u,sq,[])}
                else:
                    raise AssertionError(t)
    print(b,'chosen starts by flips after trit',results)


def punctured(a,b):
    # All double-free lower slabs with independent nonempty holes.
    # Reflect in the middle plane to get a genuine four-floor tiling.
    s = a*b
    _,_,_,sq,hx = ls.setup(a,b,4)
    sq = [c for c in sq if max(c)<2*s]
    hx = [c for c in hx if max(c)<2*s]
    t = [-1]*(4*s)
    holes = set()
    stats = Counter()

    def empty_cycle():
        unseen = {p for p in range(s) if t[p]!=p+s}
        while unseen:
            group = {unseen.pop()}
            todo = list(group)
            for p in todo:
                for q in (t[p],t[p+s]):
                    if q%s in unseen:
                        unseen.remove(q%s)
                        group.add(q%s)
                        todo.append(q%s)
            if group & holes:
                continue
            # Horizontal ray just above each hole.
            rises = [p for p in group if t[p]==p+a or t[p+s]==p+s+a]
            if not any(sum(p>q and p//a==q//a for p in rises)%2 for q in holes):
                return True
        return False

    def score(u):
        rows = [p//a for p in range(s) if u[p]==p+s]
        return -len(rows),sum(rows)

    def check():
        stats['slabs'] += 1
        if not empty_cycle():
            return
        for p in range(2*s):
            t[(3-p//s)*s+p%s] = (3-t[p]//s)*s+t[p]%s
        seed = bytes(t)
        assert all(seed[q]==p for p,q in enumerate(seed))
        old = score(seed)
        # Either improve the extremal choice by <=4 flips or gain two
        # outer verticals by one trit followed by <=3 flips.
        reach = {seed}
        for n in range(1,5):
            reach = {v for u in reach for _,v in ls.moves(u,sq,[])}
            if any(score(v)<old for v in reach):
                stats['flip',n] += 1
                return
        reach = {u for _,u in ls.moves(seed,[],hx)}
        for n in range(4):
            if any(score(v)[0]==old[0]-2 for v in reach):
                stats['trit',n] += 1
                return
            reach = {v for u in reach for _,v in ls.moves(u,sq,[])}
        raise AssertionError(seed)

    def visit(p):
        while p<2*s and t[p]!=-1:
            p += 1
        if p==2*s:
            if holes:
                check()
            return
        if p>=s:
            h = p-s
            if h-a not in holes and (h%a==0 or h-1 not in holes):
                holes.add(h)
                t[p] = p+s
                visit(p+1)
                t[p] = -1
                holes.remove(h)
        for q in (p+1,p+a,p+s):
            if q>=2*s or t[q]!=-1:
                continue
            if q==p+1 and q%a==0 or q==p+a and q//s!=p//s:
                continue
            if p>=s and t[p-s]==q-s:
                continue
            t[p],t[q] = q,p
            visit(p+1)
            t[p] = t[q] = -1
    visit(0)
    print(a,b,stats)


def cancellation(a,b):
    # Walk the lower open path, then realize its inner edges upstairs.
    s = a*b
    squares = {frozenset(c):c for c in ls.setup(a,b,4)[3]}
    def flip(t,p,q,z):
        i,j = p+z*s,q+z*s
        cycle = squares[frozenset((i,j,i+s,j+s))]
        (_,u), = ls.moves(t,[cycle],[])
        return u

    stats = Counter()
    for t in ls.tilings(a,b,4):
        if crossings(t)!=2:
            continue
        p,q = [p for p in range(s) if t[p+s]==p+2*s]
        if q-p==a or (q==p+1 and q%a):
            continue
        path = [p]
        while path[-1]!=q:
            i = path[-1]+(len(path)+1)%2*s
            path.append(t[i]%s)
        inside = list(zip(path[1::2],path[2::2]))
        u = t
        for i,j in inside:
            if u[i+2*s]!=j+2*s:
                if u[i+2*s]!=i+3*s or u[j+2*s]!=j+3*s:
                    break
                u = flip(u,i,j,2)
            u = flip(u,i,j,1)
        else:
            assert crossings(u)==len(path)
            for i,j in zip(path[::2],path[1::2]):
                u = flip(u,i,j,1)
            assert not crossings(u)
            stats[len(path)] += 1
    print(a,b,'cancellations by path size',stats)


if __name__ == '__main__':
    for b in range(3,6):
        corner(b)
    for b in range(3,13):
        zigzag(b)
    for a,b in ((3,4),(3,5),(3,6),(4,4)):
        punctured(a,b)
    for a,b in ((2,3),(2,4),(3,3)):
        cancellation(a,b)
