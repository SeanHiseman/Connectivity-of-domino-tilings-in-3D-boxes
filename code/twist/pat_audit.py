"""Second check of the proof. Independently validate every initial clause and
check the hints by assigning truth values. No solver, no search code."""
from collections import Counter
import gzip
from itertools import combinations, product
import json

from pat_core import Box, seeds
from pat_verify import PROOF, formula


def replay(w):
    orig, now = {}, {}
    for seq in w:
        c = list(map(tuple,seq))
        assert len(set(c)) == len(c) in (4,6)
        for p,q in zip(c,c[1:]+c[:1]):
            assert sum(abs(x-y) for x,y in zip(p,q)) == 1
        if len(c)==6:
            cube = set(product(*(range(min(v),min(v)+2) for v in zip(*c))))
            assert set(c) <= cube
            p,q = cube-set(c)
            assert all(x!=y for x,y in zip(p,q))
        for x,y in zip(c[::2],c[1::2]):
            if x not in now:
                assert y not in now
                orig[x], orig[y] = y,x
            else:
                assert now[x]==y and now[y]==x
        for x,y in zip(c[1::2],c[2::2]+c[:1]):
            now[x], now[y] = y,x
    def score(u):
        return (sum(p[2]==1 and q[2]==2 for p,q in u.items()),
                -sum(p[2] in (0,2) and q[2]==p[2]+1 for p,q in u.items()))
    assert score(now) < score(orig)
    return [(p,q) for p,q in orig.items() if p<q]


def audit(clauses,walks):
    b = Box(6,6,4)
    pts = list(product(range(6),range(6),range(4)))
    expected = {(p,q) for p,q in combinations(pts,2) if sum(abs(i-j) for i,j in zip(p,q))==1}
    assert set(b.var)==expected and set(b.var.values())==set(range(1,349))
    def var(p,q):
        return b.var[tuple(sorted((p,q)))]
    def up(p,h):
        return var((*p,h),(*p,h+1))
    def side(p,q,h):
        return var((*p,h),(*q,h))
    sites = list(product(range(6),repeat=2))
    rest = Counter(map(frozenset,clauses))
    def deduct(*c):
        rest[frozenset(c)] -= 1
    for p in pts:
        incident = [k for e,k in b.var.items() if p in e]
        deduct(*incident)
        for i,j in combinations(incident,2):
            deduct(-i,-j)
    deduct(*(up(p,1) for p in sites))
    for i,p in enumerate(sites,349):
        deduct(-up(p,1),i if sum(p)%2==0 else -i)
        if sum(p)%2:
            continue
        for j,q in enumerate(sites,349):
            if sum(abs(x-y) for x,y in zip(p,q))!=1:
                continue
            deduct(-i,j)
            l,u = -side(p,q,1), -side(p,q,2)
            a,c = -up(p,0),-up(q,0)
            d,e = -up(p,2),-up(q,2)
            deduct(i,-j,l,u)
            deduct(i,-j,a,c,u)
            deduct(i,-j,l,d,e)
            deduct(i,-j,a,c,d,e)
    assert min(rest.values())==0
    initial = sum(rest.values())
    for w in seeds(6)+walks:
        for swap,sx,sy,flip in product(range(2), (1,-1), (1,-1), range(2)):
            def f(x,y,z):
                return sx*(y if swap else x),sy*(x if swap else y),3-z if flip else z
            support = replay([[f(*p) for p in c] for c in w])
            coords = list(zip(*(p for d in support for p in d)))
            for dx,dy,dz in product(*(range(-min(v),6-max(v)) for v in coords[:2]),(-2,0,2)):
                if min(coords[2])+dz<0 or max(coords[2])+dz>3:
                    continue
                def shift(p):
                    return p[0]+dx,p[1]+dy,p[2]+dz
                rest.pop(frozenset(-var(shift(p),shift(q)) for p,q in support),None)
    assert not any(rest.values())
    print(initial,'support clauses independently validated',flush=True)


def verify():
    if not __debug__:
        raise RuntimeError("enable assertions")
    with gzip.open(PROOF,'rt') as f:
        walks = json.loads(next(f))
        clauses = formula(walks)
        audit(clauses,walks)
        lits = {i:i for i in range(-384,385)}
        db = [None] + [tuple(set(c)) for c in clauses]
        for line in f:
            c, hints = line.split(' 0 ') if not line.startswith('0 ') else ('',line[2:])
            goal = tuple({lits[int(v)] for v in c.split()})
            true = {-v for v in goal}
            for hint in map(int,hints.split()):
                assert 0<hint<len(db)
                left = [v for v in db[hint] if -v not in true]
                if not left:
                    break
                assert len(left)==1 and -left[0] not in true
                true.add(left[0])
            else:
                raise ValueError('no conflict')
            db.append(goal)
    assert db[-1]==()
    print('second proof check OK',len(db)-1)


if __name__=='__main__':
    verify()
