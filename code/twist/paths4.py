"""List all positive extrema and their trits. Run python -B paths4.py."""
from collections import Counter
import json

import landscape as ls
from count import count
from cut4 import profile


def score(t,a):
    s = len(t)//4
    d = sum(t[i]==i+s for i in range(s,2*s))
    rows = [i%s//a for z in (0,2) for i in range(z*s,(z+1)*s) if t[i]==i+s]
    return d,-len(rows),sum(rows)


def projections(t,a):
    s = len(t)//4
    ends = {i for i in range(s) if t[i+s]==i+2*s}
    starts = sorted(i for i in ends if (i%a+i//a)%2==0)
    for outer,inner in ((0,s),(3*s,2*s)):
        unseen = {i for i in range(s) if t[i+outer]!=i+inner}
        paths,cycles = [],[]
        for p in starts+list(range(s)):
            if p not in unseen:
                continue
            walk = []
            u = p
            while u in unseen:
                unseen.remove(u)
                walk.append(u)
                u = t[u+(outer if len(walk)%2 else inner)]%s
            if p in ends:
                assert walk[-1] in ends and u==walk[-1] and p in starts
                paths.append(walk)
            else:
                assert u==p and len(walk)>=4
                cycles.append(walk)
        assert len(paths)*2==len(ends)
        yield paths,cycles


def inside(c,x,y,a):
    return sum((p//a>y)!=(q//a>y) and p%a>x for p,q in zip(c,c[1:]+c[:1]))%2


def category(slabs,a):
    (p,c),(q,d) = slabs
    ends = [i for path in p for i in (path[0],path[-1])]
    if any(not any(inside(r,i%a,i//a,a) for i in ends) for r in c+d):
        return 'empty'
    if c or d:
        return 'enclosing'
    return 'two' if len(p)==1 else 'many'


def geometry(slabs):
    (lower,_),(upper,_) = slabs
    diverge,meet,lenses = set(),set(),[]
    for p in lower:
        for q in upper:
            shared = set(p)&set(q)
            for v in shared:
                i,j = p.index(v),q.index(v)
                if i and j and p[i-1]!=q[j-1]:
                    meet.add(v)
                if i+1<len(p) and j+1<len(q) and p[i+1]!=q[j+1]:
                    diverge.add(v)
            # A simple lens has at least one arc with no internal shared site
            # if we restrict to consecutive encounters on the lower path.
            hits = [i for i,v in enumerate(p) if v in shared]
            for i,j in zip(hits,hits[1:]):
                u,v = q.index(p[j]),q.index(p[i])
                step = 1 if v>u else -1
                cycle = p[i:j+1]+[q[h] for h in range(u+step,v,step)]
                if len(cycle)>=4:
                    lenses.append(cycle)
    return diverge,meet,lenses


def location(z,q,p,a,b,geom):
    x,y = min(p%a,q%a),min(p//a,q//a)
    f = x+y*a
    face = {f,f+1,f+a,f+a+1}
    diverge,meet,lenses = geom
    tags = ('D' if face & diverge else '')+('M' if face & meet else '')
    if any(inside(c,x+.5,y+.5,a) for c in lenses):
        tags += 'L'
    if x in (0,a-2) or y in (0,b-2):
        tags += 'B'
    return tags or '-'


def trits(t,hexes):
    s = len(t)//4
    for _,u in ls.moves(t,[],hexes):
        q, = [i for i in range(3*s) if t[i]==i+s and u[i]!=i+s]
        p, = [i for i in range(3*s) if u[i]==i+s and t[i]!=i+s]
        assert p//s==q//s
        yield (q//s,q%s,p%s),u


def enumerate_box(a,b,stats,out):
    _,_,_,sq,hx = ls.setup(a,b,4)
    owner,tops = {},[]
    for root,(w,d) in sorted(stats.items()):
        if not d[0]:
            continue
        index = len(tops)
        assert root not in owner
        owner[root] = index
        group = [root]
        for t in group:
            for _,u in ls.moves(t,sq,[]):
                if u not in owner:
                    owner[u] = index
                    group.append(u)
                assert owner[u]==index
        assert len(group)==w and min(group)==root
        best = min(score(t,a) for t in group)
        assert best[:2]==(d[0],d[3])
        tops.append((best,[t for t in group if score(t,a)==best]))
    classes,sites = Counter(),Counter()
    for index,(best,ts) in enumerate(tops):
        for t in ts:
            slabs = list(projections(t,a))
            name = category(slabs,a)
            classes[name,best[0]] += 1
            geom = geometry(slabs)
            good,bad = [],[]
            for mv,u in trits(t,hx):
                dest = tops[owner[u]][0][:2] if u in owner else (0,)
                tags = location(*mv,a,b,geom)
                (good if dest<best[:2] else bad).append([*mv,tags,*dest])
            assert good
            if name!='empty':
                sites['starts'] += 1
                sites['good'] += len(good)
                sites['bad'] += len(bad)
                sites['all'] += not bad
                for j in 'DMLB-':
                    sites[j] += any(j in m[3] for m in good)
                sites['middle'] += any(m[0]==1 for m in good)
            row = dict(base=[a,b],component=index,score=best,case=name,
                       slabs=slabs,good=good,bad=bad)
            print(json.dumps(row,separators=(',',':')),file=out)
    print(a,b,len(tops),len(owner),classes,sites,flush=True)


if __name__ == '__main__':
    with open('paths4.jsonl','w',encoding='utf8') as out:
        for a,b in ((3,4),(3,5),(3,6),(4,4),(4,5)):
            stats,edges = profile(a,b)
            assert sum(w for w,d in stats.values())==count(a,4,b)
            print(len(stats),'components',len(edges),'edges')
            enumerate_box(a,b,stats,out)
