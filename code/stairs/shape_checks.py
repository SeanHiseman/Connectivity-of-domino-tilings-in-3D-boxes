"""Generate and replay (X) pairs. python shape_checks.py attack t [box dimensions]
or python shape_checks.py replay paths.jsonl ... ."""
import json, sys, time, random
from itertools import combinations, count
from collections import Counter
from audit_layers import up, layers
from path_attack import moves, record

# Matching oracle with walls. A fixed matching of all interior cells of
# parity l is extended to any desired basis by ordinary augmentations.
class Box:
    def __init__(self, t, far):
        self.t, self.far = t, far
        self.L = layers(far)[:t+1]
        self.E = frozenset(self.L[-2])
        self.nb = {x: sorted(up(x) | ({y for y in self.L[i+1] if x in up(y)} if i<t-1 else set()))
                   for i in range(t-1,-1,-2) for x in self.L[i]}
        self.base = {}
        for i in range(t-3,-1,-2):
            for x in sorted(self.L[i]):
                assert self.aug(x, self.base, set())
        self.size = sum(map(len,self.L[t-2::-2]))-len(self.base)
        self.down = {x:[y for y in sorted(self.L[t]) if x in up(y)] for x in self.E}
        self.known = {}

    def aug(self, x, mate, seen):
        for y in self.nb[x]:
            if y not in seen:
                seen.add(y)
                if y not in mate or self.aug(mate[y],mate,seen):
                    mate[y] = x
                    return True
        return False

    def match(self,H):
        mate = self.base.copy()
        if len(H)==self.size and all(self.aug(x,mate,set()) for x in H):
            return mate

    def circ(self,H):
        if H not in self.known:
            if len(self.known)>600:
                self.known.clear()
            mate = self.match(H)
            assert mate
            link = {}
            for x in self.E-H:
                seen = set()
                assert not self.aug(x,mate,seen)
                link[x] = frozenset(mate[y] for y in seen if mate[y] in H)
            self.known[H] = link
        return self.known[H]

    def start(self,rng,fixed):
        # Greedy basis biased towards side bands. Reject if the forced
        # cycle cannot be included or a low wall obstructs completion.
        used = set(fixed.values())
        order = sorted(self.E-used)
        k = rng.randrange(3)
        weight = rng.choice([0,.2,2,-2])
        order.sort(key=lambda x: rng.random()+weight*x[k])
        mate = self.base.copy()
        H = frozenset(x for x in order if self.aug(x,mate,set()))
        if len(H)!=self.size:
            return
        D = fixed.copy()
        def fill(d,seen):
            for c in rng.sample(self.down[d],len(self.down[d])):
                if c not in seen and c not in fixed:
                    seen.add(c)
                    if c not in D or fill(D[c],seen):
                        D[c] = d
                        return True
            return False
        if all(fill(d,set()) for d in sorted(self.E-H-used)):
            return D,H

    def cycle(self,rng):
        # A simple polygon of up-neighbors using distinct cells of C.
        root = rng.choice(sorted(self.E))
        def walk(x,D):
            if len(D)>10:
                return
            for c in rng.sample(self.down[x],len(self.down[x])):
                if c in D:
                    continue
                for y in rng.sample(sorted(up(c)-{x}),len(up(c))-1):
                    if y==root and len(D)>=3:
                        return list(D.items())+[(c,x)]
                    if y not in D.values() and y!=x:
                        result = walk(y,{**D,c:x})
                        if result:
                            return result
        return walk(root,{})

    def targets(self,D,H,rng):
        # Paths sharing no cells or endpoints, each blocked on its own.
        reverse = {v:c for c,v in D.items()}
        ci = self.circ(H)
        blocked = []
        simple = []
        def grow(start,x,p):
            c = reverse[x]
            for y in up(c)-{x}:
                q = p+[(c,y)]
                if y in H:
                    if y not in ci[start]:
                        blocked.append((start,y,q))
                    elif len(q)>=2 and all(y not in ci[D[a]] for a,b in q[1:]):
                        simple.append(q)
                elif len(q)<6 and reverse[y] not in dict(q):
                    grow(start,y,q)
        for x in reverse:
            grow(x,x,[])
        rng.shuffle(blocked)
        for (x,h,p),(y,g,q) in combinations(blocked,2):
            if g in ci[x] and h in ci[y] and not dict(p).keys() & dict(q).keys():
                assert self.match(H-{g,h}|{x,y})
                yield 'joint', p+q
                break
        if simple:
            yield 'path',rng.choice(simple)
        if any(self.far[i]<self.t for i in range(3)):
            # Include ordinary pairs even on layers with few hard examples.
            one = [[(c,h)] for c,x in D.items() for h in up(c)&ci[x]]
            if one:
                yield 'single',rng.choice(one)


def solve(X,A,B,kind,file,cap):
    # Prefer short routes using nearby cells. A restricted failure never
    # counts as disconnection. Fall back to the full graph.
    H = X.E-set(dict(A).values())
    G = X.E-set(dict(B).values())
    assert X.match(G)
    active = {c for c,d in A-B}
    for radius in range(3):
        side = {A:None}
        todo = [(A,H)]
        for m,h in todo:
            for n,g in moves(X,m,h):
                if n in side or any(c not in active for c,d in n-m):
                    continue
                side[n] = m
                if n==B:
                    route = [B]
                    while route[-1]!=A:
                        route.append(side[route[-1]])
                    return record(file,X.t,A,B,route[::-1],far=X.far,kind=kind)
                todo.append((n,g))
            if len(side)>80:
                break
        cells = set().union(*(up(c) for c in active))
        active |= {c for c,d in A if up(c)&cells}
    # Prefer changes agreeing with B. Especially useful for long cycles.
    import heapq
    serial = count()
    queue = [(0,next(serial),A,H,0)]
    side = {A:None}
    route = None
    while queue and len(side)<cap:
        _,_,m,h,depth = heapq.heappop(queue)
        if m==B:
            route = [B]
            while route[-1]!=A:
                route.append(side[route[-1]])
            route.reverse()
            break
        for n,g in moves(X,m,h):
            if n in side:
                continue
            side[n] = m
            heapq.heappush(queue,(depth+5*len(n-B),next(serial),n,g,depth+1))
    if not queue and route is None:
        route = []
    result = record(file,X.t,A,B,route,far=X.far,kind=kind,cap=cap)
    if route==[]:
        raise RuntimeError('disconnected',file)
    return result


def attack(t,far):
    X = Box(t,far)
    rng = random.Random(4168+t)
    file = 'logs/shapes_%s_%s.jsonl'%(t,'x'.join(str(x+1) for x in far) if min(far)<t else 'free')
    count = Counter()
    end = time.monotonic()+55
    for i in range(1500):
        if time.monotonic()>end:
            break
        cycle = X.cycle(rng) if i%3==0 and count['cycle']<12 else None
        pair = X.start(rng,dict(cycle or []))
        if not pair:
            continue
        D,H = pair
        count['states'] += 1
        pairs = list(X.targets(D,H,rng))
        if cycle:
            pairs.append(('cycle',[(c,y) for (c,x),(_,y) in zip(cycle,cycle[1:]+cycle[:1])]))
        for kind,change in pairs:
            if count[kind]>=12:
                continue
            R = solve(X,frozenset(D.items()),frozenset((D|dict(change)).items()),kind,file,12000)
            count[kind]+=1
            if 'status' in R:
                count[R['status']]+=1
        if min(count['cycle'],count['joint'])>=12:
            break
    print(file, dict(count),flush=True)


def decode(p):
    return frozenset((tuple(c),tuple(x)) for c,x in p)


def replay(file):
    seen = Counter()
    X = None
    for line in open(file):
        r = json.loads(line)
        t = r['t']
        if X is None:
            X = Box(t,tuple(r.get('far',[t]*3)))
        A,B = decode(r['A']),decode(r['B'])
        if r.get('status')=='cap':
            r = solve(X,A,B,r.get('kind','path'),file+'.retry',100000)
            print(file,'retry',r.get('status','joined'),r.get('steps'),r.get('extra'),flush=True)
        seen[r.get('status','joined')] += 1
    print(file,dict(seen),flush=True)


if __name__=='__main__':
    if sys.argv[1]=='attack':
        t = int(sys.argv[2])
        attack(t,tuple(int(s)-1 for s in sys.argv[3:]) or (t,t,t))
    else:
        for name in sys.argv[2:]:
            replay(name)
