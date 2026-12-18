"""For each fork, try to assign distinct blockers to both branches."""
from recursion import M, up, down, layer
from collections import Counter
from itertools import combinations
import random,sys,time


def blocked(d,c1,c2,ci,fs):
    # Search the finite tree of helper assignments. Whenever a covered
    # partner is reached its actual matching cell has to be assigned.
    def extend(todo,used,seen,path):
        if not todo:
            return path
        x = min(todo)
        for c in down(x):
            if c in used:
                continue
            more = set(up(c))&fs[x]-seen
            if more<=ci.keys():
                res = extend((todo-{x})|more, used|{c}, seen|more, path+[(x,c)])
                if res is not None:
                    return res
    start = (set(up(c1)+up(c2)) & fs[d])-{d}
    if start<=ci.keys():
        return extend(start,{c1,c2},start|{d},[])


def test(l,n):
    rng = random.Random(l)
    st = Counter()
    m = M(l)
    end = time.monotonic()+80
    for _ in range(n):
        if time.monotonic()>end:
            break
        w = rng.choices(range(-2,3),k=3)
        cut = rng.choices([0,1,2,3,l-3,l-4],k=3)
        sign = rng.choices([-1,1],k=3)
        def score(x):
            return (sum(a*b for a,b in zip(w,x)) + rng.random()*rng.choice([1,3,6]) +
                    30*sum(s*(a<=b) for a,b,s in zip(x,cut,sign)))
        m.reset()
        H = {x for x in sorted(m.L,key=score) if m.add(x) is True}
        ci = {x:m.add(x,False)&H for x in set(m.L)-H}
        fs = {x:frozenset(r|{y for y,s in ci.items() if s<=r}) for x,r in ci.items()}
        st['bases']+=1
        for d,F in fs.items():
            if len(F)==len(m.L):
                continue
            for a,b in combinations([c for c in down(d) if set(up(c))-F],2):
                st['forks']+=1
                if any(x in H&F for x in up(a)+up(b)):
                    st['direct']+=1
                    continue
                ans = blocked(d,a,b,ci,fs)
                if ans is not None:
                    st['blocked']+=1
                    if st['blocked']==1:
                        print('blocked',l,'fork',d,a,b,'helpers',ans,'holes',sorted(H),flush=True)
                else:
                    st['helper']+=1
    print(l,dict(st),flush=True)


if __name__=='__main__':
    for l in range(4,13):
        test(l,int(sys.argv[1]))
