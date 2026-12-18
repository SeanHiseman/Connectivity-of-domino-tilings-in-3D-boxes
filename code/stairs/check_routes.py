"""Independent validation of all saved (X) walks. No search code imported."""
import json
from pathlib import Path
from collections import Counter
from functools import cache
from itertools import product, combinations


def near(a,b):
    return sum(abs(x-y) for x,y in zip(a,b))==1


@cache
def board(t,far):
    points = list(product(*(range(x+1) for x in far)))
    L = {x for x in points if sum(x)==t-1}
    lower = {x for x in points if sum(x)<t-1}
    white = {x for x in lower if (t-sum(x))%2==0}
    return L, {x:[y for y in lower|L if near(x,y)] for x in white}


@cache
def ok(t,far,covered):
    L,N = board(t,far)
    mate = {}
    def aug(x,seen):
        for y in N[x]:
            if y not in covered and y not in seen:
                seen.add(y)
                if y not in mate or aug(mate[y],seen):
                    mate[y] = x
                    return True
        return False
    return (len(N)*2==sum(sum(x)<t-1 for x in product(*(range(a+1) for a in far)))+len(L-covered)
            and all(aug(x,set()) for x in N))


def decode(p):
    return {tuple(x):tuple(y) for x,y in p}


def check(r):
    t = r['t']
    far = tuple(r.get('far',[t]*3))
    A,B = decode(r['A']),decode(r['B'])
    assert A.keys()==B.keys() and all(sum(x)==t and all(0<=a<=b for a,b in zip(x,far)) for x in A)
    def valid(D):
        return (len(set(D.values()))==len(A) and all(near(x,y) and y in board(t,far)[0] for x,y in D.items())
                and ok(t,far,frozenset(D.values())))
    assert valid(A) and valid(B)
    cells = {x for x in A if A[x]!=B[x]}
    groups = []
    left = set(cells)
    while left:
        q = [left.pop()]
        for x in q:
            for y in list(left):
                if A[x]==B[y] or A[y]==B[x]:
                    q.append(y)
                    left.remove(y)
        groups.append(q)
    kind = r.get('kind','path')
    if kind=='joint':
        assert len(groups)>1
        for n in range(1,len(groups)):
            for subset in combinations(groups,n):
                assert not valid(A|{x:B[x] for g in subset for x in g})
    elif kind=='cycle':
        assert len(groups)==1 and len(cells)>=4 and set(A.values())==set(B.values())
    elif kind=='path':
        assert len(groups)==1 and len(cells)>=2 and set(A.values())!=set(B.values())
        H = board(t,far)[0]-set(A.values())-set(B.values())
        for x in set(A[c] for c in cells)&set(B[c] for c in cells):
            assert not ok(t,far,frozenset(board(t,far)[0]-H-{x}))
    else:
        assert kind=='single' and len(cells)==1
    D = A.copy()
    touched = set()
    for step in r['steps']:
        p = decode(step)
        assert all(D[x]!=p[x] for x in p)
        if len(p)!=1:
            assert len(p)==3 and {D[x] for x in p}==set(p.values())
            pts = [*p,*p.values()]
            assert all(max(a)-min(a)==1 and sum(a)-6*min(a)==3 for a in zip(*pts))
        D.update(p)
        touched.update(p)
        assert valid(D)
    assert D==B and len(touched-cells)==r['extra']
    return kind,len(cells),len(r['steps']),r['extra']


def records(f):
    retry = Path(str(f)+'.retry')
    extra = list(map(json.loads,retry.open())) if retry.exists() else []
    for r in map(json.loads,f.open()):
        if 'status' in r:
            assert r['status']=='cap'
            retry = next(s for s in extra if s['A']==r['A'] and s['B']==r['B'] and 'steps' in s)
            r = r|retry
        yield r


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run without -O so that all checks are enabled.')
    totals = Counter()
    paths = Counter()
    for f in sorted(Path('logs').glob('*.jsonl')):
        if not f.name.startswith(('joint_','path_pairs_','shapes_')):
            continue
        counts = Counter()
        for r in records(f):
            k,n,d,e = check(r)
            if 'state' in r and 'status' in r:
                print('resolved',r['t'],'state',r['state'],'cells',n,'moves',d,'extra',e)
            counts[k]+=1
            totals['wall' if min(r.get('far',[r['t']]))<r['t'] else 'free',k]+=1
            if k=='path' and n==2:
                paths[d,e]+=1
            totals['moves']+=d
        print(f,dict(counts),flush=True)
    print('checked',dict(totals),'two-cell (moves, extra)',dict(sorted(paths.items())))
    print('records',sum(totals.values())-totals['moves'],'two-cell paths',sum(paths.values()))
