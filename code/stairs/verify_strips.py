"""Verify the family of strips by checking every projected move and its completion."""
from pathlib import Path
from math import comb
from itertools import product
from local24 import fill
from strip_paths import routes
from verify24 import neighbors, perfect
from verify_bridges24 import moves, matching, step


def layer(t):
    return {(i,t-k-i,k) for k in range(t+1) for i in range(t-k+1)}


def exposed(B,s):
    # Move the unmatched vertex in B - s along alternating paths.
    M = matching(fill(B))
    assert M.keys()==B
    queue = [M[s]]
    seen = set(queue)
    for u in queue:
        for v in neighbors(u):
            if v in M and v!=s and M[v] not in seen:
                queue.append(M[v])
                seen.add(M[v])
    return seen


def family(t,a,b,p):
    w = a+b
    h = t-w+1
    q = (t+1)**2//4-w*(t-w)-2*t+3
    assert 0<=p<=a-2 and b>=1 and 0<=q<=t-w-3 and h>=5
    X = {x for x in layer(t) if 2<=x[2]<=h and (x[0]<a or x[1]<b)}
    Y = {x for x in layer(t-1) if 2<=x[2]<=h and (x[0]<a or x[1]<b)}
    E = {x for x in layer(t) if x[2]<=1 and x[1]>0 and not (x[2]==1 and x[0] in (p,p+1))}
    Q = {(t-2-b-i,b+i,2) for i in range(q)}
    C = X|E|Q
    fixed = {x:(x[0],x[1]-1,0) for x in E if x[2]==0}
    fixed.update({x:(x[0]-1,x[1],2) for x in Q})
    S = {x for x in layer(t-1)-Y if x[2]>=2}
    H = S-{fixed[x] for x in Q}
    P = {x for k in range(t-1) for x in layer(k) if x[2] or k<t-3}
    return X,C,fixed,H,P


def check(t,a,b):
    w = a+b
    h = t-w+1
    X,C,fixed,H,P = family(t,a,b,0)
    B = P|H
    r = (a,t-a-2,2)
    s = (a,t-a-3,2)
    assert len(X)==w*(t-w) and s in H and r not in C
    try:
        reach = exposed(B,s)
    except RuntimeError:
        assert not perfect(B)
        return [(f't={t} a={a} b={b} lower untileable',None,0)]
    F = {tuple(x[j]-(j!=i) for j in range(3)) for x in X|{r} for i in range(3)}
    F = {x for x in F if min(x)>=0 and x[2]<h}
    assert F<=reach,(t,a,b,F-reach)
    O = {x for x in layer(t-1) if x[2]==1}

    def complete(M,N,y):
        A,D = matching(M.items()),matching(N.items())
        assert M.keys()==N.keys()==C|{r} and y in A and y in D
        assert A.keys()<=high|{y} and D.keys()<=high|{y}
        change = {x for x in M if M[x]!=N[x]}
        for old,new in moves(min(change)):
            if not change<=old.keys() or not old.keys()<=(high|{y}|F):
                continue
            if any(A.get(x,v)!=v for x,v in old.items()):
                continue
            if any(D.get(x,v)!=v for x,v in new.items()):
                continue
            T = A|old
            step(T,[(x,v) for x,v in new.items() if x<v])
            if not D.items()<=T.items():
                continue
            # The two k=0 rows and one O are tiled by the row chain.
            left = (high|{y})-T.keys()
            if len(left&O)!=1:
                continue
            used = T.keys()&P
            if (left-O==H and not used) or (left-O==H-{s} and len(used)==1 and used<=F):
                return
        raise AssertionError((t,a,b,[(x,M[x],N[x]) for x in change]))

    lines = []
    for p in range(a-1):
        X,C,fixed,H,P = family(t,a,b,p)
        assert P|H==B
        high = layer(t-1)|C|{r}
        lengths = []
        for short in (False,True):
            found = set()
            for helper,y,path in routes(t,a,b,p,short):
                assert helper==r and y in neighbors(r) and sum(y)==t+1
                found.add(y)
                exits = []
                for M in [path[0],path[-1]]:
                    assert M[r]==y
                    i, = [x[0] for x in X if M[x] in O]
                    exits.append(i)
                assert p in exits and (p+1 if short else t-b-1) in exits
                for M,N in zip(path,path[1:]):
                    complete(M|fixed,N|fixed,y)
                lengths.append(len(path)-1)
            assert len(found)==3
        n = t-w
        sizes = [comb(n+a-2-p,a-1-p)*(t-2-p),comb(n+a-2-p,a-2-p),comb(n-1+b,b-1)]
        lines.append((f't={t} a={a} b={b} p={p} lower={len(B)} exposed={len(F)} components={sizes} links={lengths}',p,sum(lengths)))
    return lines


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Use assertions.')
    lines = []
    exterior = []
    links = 0
    for t in range(12,30):
        dims = (t+1,t+1,t+2-t%2)
        outer = {x for x in product(*map(range,dims)) if sum(x)>=t}
        for w in range(3,t//2+1):
            if 0<=(t+1)**2//4-w*(t-w)-2*t+3<=t-w-3:
                for a in range(2,w):
                    b = w-a
                    for line,p,count in check(t,a,b):
                        lines.append(line)
                        print(line,flush=True)
                        if p is None:
                            continue
                        links += count
                        r = (a,t-a-2,2)
                        V = outer-family(t,a,b,p)[1]
                        choices = V.intersection(neighbors(r))
                        assert len(choices)==3 and choices<=exposed(V,r)
                        exterior.append(f'{t} {a} {b} {p} box {dims} exterior dominoes {len(V)//2} all three partners OK')
    n = len(exterior)
    exterior.append(f'{n} regions, {3*n} exterior choices, {6*n} projected walks, {links} links')
    print(exterior[-1])
    Path('logs/strips.txt').write_text('\n'.join(lines)+'\n')
    Path('logs/strip_exteriors.txt').write_text('\n'.join(exterior)+'\n')
