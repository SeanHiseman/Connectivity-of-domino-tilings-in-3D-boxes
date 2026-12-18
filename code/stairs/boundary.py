"""Stress the downward shadow of full cyclic flats and nested exchanges."""
from collections import Counter
from itertools import combinations
import random, time, sys
from recursion import M, layer, up, down


def coverable(cells,B):
    match = {}
    def go(c,seen):
        for x in neighbors[c]&B-seen:
            seen.add(x)
            if x not in match or go(match[x],seen):
                match[x]=c
                return True
        return False
    return all(go(c,set()) for c in cells)


def test(l,num):
    global neighbors
    neighbors = {c:set(up(c)) for c in layer(l+1)}
    rng = random.Random(l)
    m = M(l)
    st = Counter()
    end = time.monotonic()+65
    for k in range(num):
        if time.monotonic()>end:
            break
        sides = rng.choices(range(3),k=3)
        cut = rng.choices([0,1,2,3,l-3,l-4],k=3)
        w = rng.choices(range(-2,3),k=3)
        def score(x):
            return (sum(a*b for a,b in zip(w,x)) + rng.random()*3 +
                    30*sum(x[a]<=b for a,b in zip(sides,cut)))
        m.reset()
        H = {x for x in sorted(m.L,key=score) if m.add(x) is True}
        ci = {x:m.add(x,False)&H for x in set(m.L)-H}
        Fs = {x:frozenset(r|{y for y,s in ci.items() if s<=r}) for x,r in ci.items()}
        # Greatest set of covered points that can be blocked: every candidate
        # has a cell for which all alternatives in its own flat stay in B.
        B = set(ci)
        while True:
            blocked = {x:[c for c in down(x) if neighbors[c]&Fs[x]<=B] for x in B}
            new = {x for x in B if blocked[x]}
            if new==B:
                break
            B = new
        for x in B:
            if len(blocked[x])>=2 and len(ci[x])<len(H):
                st['two dead directions']+=1
                if st['two dead directions']==1:
                    print('dead',l,x,blocked[x],'B',sorted(B),'H',sorted(H),flush=True)
        for F in set(Fs.values()):
            if len(F)==len(m.L):
                continue
            st['flats']+=1
            D = {c for x in F-H for c in down(x) if neighbors[c].isdisjoint(F&H)}
            if not coverable(D,F-H):
                st['shadow fail']+=1
                if st['shadow fail']==1:
                    print('shadow fail',l,sorted(F),sorted(F-H),flush=True)
            for d in F-H:
                if Fs[d]!=F:
                    continue
                exits = [c for c in down(d) if neighbors[c]-F]
                if len(exits)<2:
                    continue
                st['forks']+=1
                if any(len(neighbors[c]&F)==1 for c in exits):
                    st['private']+=1
                if all(c in D for c in exits):
                    st['no direct']+=1
        st['bases']+=1
    print(l,dict(st),flush=True)


if __name__=='__main__':
    for l in range(4,13):
        test(l,int(sys.argv[1]))
