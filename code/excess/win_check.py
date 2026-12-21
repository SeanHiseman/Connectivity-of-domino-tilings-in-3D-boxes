"""Independent standard-library certificate checker. No walks or solver imports."""
from array import array
from collections import Counter, deque
import gzip
from itertools import combinations, product
import json
from pathlib import Path
import sys
from time import monotonic


def audit(a,b,groups,clauses):
    # Number the grid independently, in z,y,x order then positive axis.
    sites = list(product(range(a),range(b)))
    cells = [(x,y,z) for z,y,x in product(range(4),range(b),range(a))]
    edges = sorted(((p,q) for p,q in combinations(cells,2)
                    if sum(abs(x-y) for x,y in zip(p,q))==1),
                   key=lambda e:(e[0][::-1],e[0][0]==e[1][0],e[0][2]!=e[1][2]))
    dom = dict(enumerate(edges,1))
    index = {frozenset(e):i for i,e in dom.items()}
    reach = dict(enumerate(sites,len(dom)+1))
    holes = {p:i for i,p in enumerate((p for p in cells if p[2] in (0,3)),len(dom)+len(sites)+1)}
    def link(p,q):
        return index[frozenset((p,q))]
    def up(p,z):
        return link((*p,z),(*p,z+1))
    allowed = {}
    def permit(tag,*c):
        allowed[frozenset(c)] = tag
    for p in cells:
        vs = [i for i,e in dom.items() if p in e]
        if p in holes:
            vs.append(holes[p])
        permit('cover',*vs)
        for i,j in combinations(vs,2):
            permit('overlap',-i,-j)
    for r,p in reach.items():
        black = sum(p)%2==0
        permit('reach',-up(p,1),r if black else -r)
        if black:
            for s,q in reach.items():
                if sum(abs(x-y) for x,y in zip(p,q))!=1:
                    continue
                permit('reach',-r,s)
                l,u = (-link((*p,z),(*q,z)) for z in (1,2))
                i,j,k,h = (-up(v,z) for z in (0,2) for v in (p,q))
                for src in [(l,u),(i,j,u),(l,k,h),(i,j,k,h)]:
                    permit('reach',r,-s,*src)

    # A bit labelled (S,i) is true iff at least i occurrences in S hold.
    # Permit any implication adding counts on disjoint sublists (including
    # two distinct occurrences of the same crossing literal).
    top = max(holes.values())
    for colour in (0,1):
        leaves = []
        for p in sites:
            if sum(p)%2 == colour:
                leaves += [-up(p,1)]*2 + [holes[*p,z] for z in (0,3)]
        full = Counter(leaves)
        bits = [([],0,0)] + [([x],1,x) for x in set(leaves)]
        for S,ids in groups:
            if not Counter(S) <= full:
                continue
            assert len(S)==len(ids)>1
            assert all(type(x) is int for x in S+ids)
            for i,y in enumerate(ids,1):
                assert y>max(holes.values())
                top = max(top,y)
                if Counter(S)==full and i==len(leaves)//2:
                    permit('counter',-y)
            # Check the meaning by multisets, without assuming a split point.
            small = [(T,i,v) for T,i,v in bits if len(T)<len(S) and Counter(T)<=Counter(S)]
            for T,i,v in small:
                for U,j,w in small:
                    if i+j and len(T)+len(U)<=len(S) and Counter(T+U)<=Counter(S):
                        permit('counter',ids[i+j-1],*[-k for k in (v,w) if k])
            bits += [(S,i,y) for i,y in enumerate(ids,1)]
    assert sum(len(v) for _,v in groups)==top-max(holes.values())
    assert {i for S,vs in groups for i in vs}==set(range(max(holes.values())+1,top+1))

    # Build the two matchings of each square and each cube minus antipodes.
    moves = []
    def match(c):
        if not c:
            yield 0
            return
        p = min(c)
        for q in c-{p}:
            if frozenset((p,q)) in index:
                for m in match(c-{p,q}):
                    yield m | 1<<link(p,q)
    def region(c):
        u,v = match(c)
        assert not u&v
        moves.append((c,u,v))
    for p in cells:
        for i,j in combinations(range(3),2):
            c = {tuple(x+(k==i)*s+(k==j)*t for k,x in enumerate(p)) for s,t in product(range(2),repeat=2)}
            if c<=set(cells):
                region(c)
    for x,y,z in product(range(a-1),range(b-1),range(3)):
        c = set(product([x,x+1],[y,y+1],[z,z+1]))
        for p in c:
            if p[0]==x:
                region(c-{p,(x+1,2*y+1-p[1],2*z+1-p[2])})
    cross = sum(1<<up(p,1) for p in sites)
    jewels = [(1<<up(p,z),p[1]) for p in sites for z in (0,2)]
    def score(t):
        rows = [y for bit,y in jewels if bit&t]
        return (cross&t).bit_count(),-len(rows),sum(rows)
    def distance(start,pts):
        local = [(u,v) for c,u,v in moves if c<=pts]
        target = score(start)
        todo = deque([(start,0)])
        seen = {start}
        while todo:
            t,d = todo.popleft()
            for u,v in local:
                if u&t==u or v&t==v:
                    s = t^u^v
                    if s not in seen:
                        if score(s)<target:
                            return d+1
                        todo.append((s,d+1))
                        seen.add(s)
        raise ValueError(('no descent',start))

    counts = Counter()
    depth = 0
    for c in clauses:
        assert c and all(type(i) is int and 0<abs(i)<=top for i in c) and len(c)==len(set(c))
        tag = allowed.get(frozenset(c),'support')
        counts[tag] += 1
        if tag=='support':
            assert all(-i in dom for i in c)
            pts = {p for i in c for p in dom[-i]}
            assert len(pts)==2*len(c)
            depth = max(depth,distance(sum(1<<-i for i in c),pts))
    print(dict(counts),'max depth',depth,flush=True)
    return top


def check(f):
    a,b,groups,clauses = json.loads(next(f))
    print(a,b,len(clauses),'initial',flush=True)
    n = audit(a,b,groups,clauses)
    db = [None]+[array('i',c) for c in clauses]
    # False literals have the current timestamp, including all goal literals.
    false = [0]*(2*n+1)
    for line in f:
        row = list(map(int,line.split()))
        j = row.index(0)
        goal = row[:j]
        stamp = len(db)
        for v in goal:
            assert 1<=abs(v)<=n
            false[v] = stamp
        for h in row[j+1:]:
            assert 0<h<stamp
            unit = 0
            for v in db[h]:
                if false[v]!=stamp:
                    assert not unit or unit==v
                    unit = v
            if not unit:
                break
            false[-unit] = stamp
        else:
            raise ValueError('hints do not conflict')
        db.append(array('i',goal))
    assert len(db)>len(clauses)+1 and not db[-1]
    print('VERIFIED',len(db)-1-len(clauses),'derived, final empty clause',flush=True)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    for name in sys.argv[1:]:
        start = monotonic()
        with gzip.open(Path(__file__).with_name('win_out')/(name+'.rup.gz'),'rb') as f:
            check(f)
        print('seconds',round(monotonic()-start,2),flush=True)
