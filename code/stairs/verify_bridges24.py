"""Check links of projected walks by completing each move separately."""
from collections import Counter
from functools import cache
from itertools import product
from pathlib import Path
import json
from verify_extension24 import matching, plus, step
from verify24 import neighbors, patterns, perfect


@cache
def moves(p):
    out = []
    for c in patterns(p):
        if len(c)==6 and any(sum(t)-6*min(t)!=3 for t in zip(*c)):
            continue
        for order in (c,c[:1]+c[:0:-1]):
            old = matching(zip(order[::2],order[1::2]))
            new = matching(zip(order[1::2],order[2::2]+order[:1]))
            out.append((old,new))
    return out


def link(region,M,N):
    before,after = matching(M.items()),matching(N.items())
    assert set(M)==set(N) and before.keys()<=region and after.keys()<=region
    change = {x for x in M if M[x]!=N[x]}
    for old,new in moves(min(change)):
        if not change<=old.keys() or not old.keys()<=region:
            continue
        if any(before.get(x,v)!=v for x,v in old.items()):
            continue
        if any(after.get(x,v)!=v for x,v in new.items()):
            continue
        T = before|old
        step(T,[(x,v) for x,v in new.items() if x<v])
        if not after.items()<=T.items():
            continue
        if perfect(region-T.keys()):
            return len(new)//2
    return None


A = matching(json.loads(Path('logs/pair24.json').read_text())[0])
R = set(A)
C = {x for x in R if sum(x)==24}
r = (3,19,2)
X = {x for x in C if 2<=x[2]<=19 and min(x[:2])<3}
Y = {x for x in R if sum(x)==23 and 2<=x[2]<=19 and min(x[:2])<3}
Q = sorted(x for x in C-X if x[2]>=2)


def row(e,k,D):
    # Suppress the internal X to Y matching, which can be held fixed.
    M = dict(zip(Q,D,strict=True))
    M[e,22-e,2] = (e,22-e,1)
    for x in C-X-set(Q):
        i,j,h = x
        M[x] = (i-1,j,h) if h==1 and 3<=i<=k else (i,j-1,h)
    return M


def strip(upper,lower):
    """Enumerate all matchings, independently of the row description."""
    both = upper|lower
    adj = {x:both.intersection(neighbors(x)) for x in both}
    def generate(V):
        if not V:
            yield frozenset()
            return
        a = min(V,key=lambda x:len(adj[x]&V))
        for b in adj[a]&V:
            for F in generate(V-{a,b}):
                yield F|{(a,b) if a in upper else (b,a)}
    states = list(generate(both))
    seen = {states[0]}
    queue = [states[0]]
    for M in queue:
        for N in states:
            if N in seen or len(M-N)!=3:
                continue
            step(matching(M),N-M)
            seen.add(N)
            queue.append(N)
    assert len(seen)==len(states)
    return len(states)


def ordinary():
    S = {x for x in R-Y if sum(x)==23 and x[2]>=2}
    choices = [D for D in product(*(sorted(S.intersection(neighbors(x))) for x in Q))
               if len(set(D))==len(Q)]
    assert len(choices)==7
    base = tuple(A[x] for x in Q)
    counts = Counter()
    sizes = []
    for e in (1,2,20,21,22):
        x = (e,22-e,2)
        n = strip(X-{x},Y)
        sizes.append(n*len(choices)*(21 if e==1 else 1))
        print('exit',e,'strip matchings',n,'states',sizes[-1])
        region = R-(X-{x})-Y
        for k in (range(2,23) if e==1 else [e]):
            seen = {base}
            while len(seen)<len(choices):
                D,F = next((D,F) for D in choices if D in seen for F in choices
                           if F not in seen and sum(a!=b for a,b in zip(D,F))==1)
                counts[link(region,row(e,k,D),row(e,k,F))] += 1
                seen.add(F)
            if k>2 and e==1:
                counts[link(region,row(e,k-1,base),row(e,k,base))] += 1
        if e in (20,21):
            # Hexagon at the two consecutive possible exits.
            z,v = (e+1,21-e,2),(e,21-e,2)
            assert perfect((X-{x,z})|(Y-{v}))
            counts[link(region|{z,v},row(e,e,base)|{z:v},
                        row(e+1,e+1,base)|{x:v})] += 1
    assert None not in counts
    print('states',sum(sizes),'ordinary component sizes',sizes[:2]+[sum(sizes[2:])])
    print('ordinary groups',25*len(choices),'tree links',sum(counts.values()),
          'flip',counts[2],'trit',counts[3])


def verify():
    paths = json.loads(Path('logs/bridges24.json').read_text())
    assert len(paths)==3
    for i,path in enumerate(paths,1):
        y = plus(r,i)
        states = []
        M = {}
        for changes in path:
            M = M|{tuple(x):tuple(v) for x,v in changes}
            assert M.keys()==C|{r} and y in M.values()
            states.append(M)
        for M,e in [(states[0],1),(states[-1],20)]:
            assert M[r]==y and M[e,22-e,2]==(e,22-e,1)
        counts = Counter(link(R|{r,y},M,N) for M,N in zip(states,states[1:]))
        assert None not in counts
        print('partner',y,'links',len(states)-1,'flip',counts[2],'trit',counts[3])


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    ordinary()
    verify()
