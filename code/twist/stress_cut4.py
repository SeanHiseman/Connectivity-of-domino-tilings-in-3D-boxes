"""Try to lower D from isolated four-floor tilings. Uncertified SAT input."""
from collections import Counter, defaultdict
from heapq import heappop, heappush
from random import Random

import landscape as ls
from cut4 import crossings, objective


class Box:
    def __init__(self,a,b):
        self.n,_,_,self.squares,self.hexes = ls.setup(a,b,4)
        self.strides = (1,a,a*b)
        s = a*b
        self.mid = ((1<<s)-1) << (2*self.n+s)
        self.outer = self.mid << s | self.mid >> s
        self.flips = self.patterns(self.squares)
        self.trits = self.patterns(self.hexes)

    def edge(self,p,q):
        return min(p,q) + self.n*self.strides.index(abs(p-q))

    def encode(self,t):
        return sum(1<<self.edge(p,q) for p,q in enumerate(t) if p<q)

    def decode(self,x):
        t = bytearray(self.n)
        while x:
            bit = x & -x
            axis,p = divmod(bit.bit_length()-1,self.n)
            q = p+self.strides[axis]
            t[p],t[q] = q,p
            x ^= bit
        return bytes(t)

    def patterns(self,cycles):
        # All translates of one directed move can be tested with bit shifts.
        groups = defaultdict(int)
        for c in cycles:
            edges = [self.edge(p,q) for p,q in zip(c,c[1:]+c[:1])]
            origin = min(c)
            mask = sum(1<<(e-origin) for e in edges)
            for j in (0,1):
                shifts = tuple(sorted(e-origin for e in edges[j::2]))
                groups[shifts,mask] |= 1<<origin
        return [(shifts,mask,sites) for (shifts,mask),sites in groups.items()]

    def moves(self,x,patterns):
        for shifts,mask,sites in patterns:
            for k in shifts:
                sites &= x >> k
            while sites:
                bit = sites & -sites
                yield x ^ (mask << (bit.bit_length()-1))
                sites ^= bit

    def search(self,x,d,weights,seed):
        # Best first on (matching, trits used). Only a replayed path counts.
        prev, heap = {(x,0):None}, [(0,0,x,0)]
        wD,wO,wV,wH,wN,wT = weights
        rand = Random(seed).random
        s = self.n//4
        inner = (self.mid >> (2*self.n)) | (self.mid >> self.n)
        for _ in range(2000):
            if not heap:
                return None
            _,_,x,i = heappop(heap)
            for j,patterns in ((i,self.flips),(i+1,self.trits)):
                if j > 2:
                    continue
                for u in self.moves(x,patterns):
                    if (u,j) in prev:
                        continue
                    prev[u,j] = x,i
                    m = (u & self.mid).bit_count()
                    if m < d:
                        path = []
                        end = u,j
                        while end is not None:
                            path.append(self.decode(end[0]))
                            end = prev[end]
                        path.reverse()
                        return path
                    outer = (u & self.outer).bit_count()
                    stacks = ((u>>s) & (u<<s) & self.mid).bit_count()
                    doubles = (u & (u>>s) & inner).bit_count()
                    score = wD*m + wO*outer + wV*stacks + wH*doubles + wN*rand() + wT*j
                    heappush(heap,(-score,len(prev),u,j))


def trials():
    for i in range(30):
        yield (0,0,1,3,7,0),i
    r = Random(123)
    for i in range(100):
        yield (r.randint(-1,3),r.randint(-2,2),r.randint(-1,4),
               r.randint(-1,5),r.randint(2,14),r.randint(-5,2)),i


def tiebreaks(box,t):
    # One initial trit, followed by flips. Different scores can use different paths.
    def scores(u):
        d,y,lo,neg = objective(u,6)
        x = sum(i%6 for i in range(36,72) if u[i]==i+36)
        return d,y,lo,neg,-y,x,-x
    base = scores(t)
    todo = [v for _,v in ls.moves(t,[],box.hexes)]
    seen = set(todo)
    # The square symmetries send the row sum to any of four directions.
    pending = set(range(1,7))
    for v in todo:
        score = scores(v)
        pending = {j for j in pending if (score[0],score[j]) >= (base[0],base[j])}
        if not pending or len(seen)>50000:
            break
        for _,w in ls.moves(v,box.squares,[]):
            if w not in seen:
                seen.add(w)
                todo.append(w)
    return tuple(sorted(pending))


def run(reps):
    box = Box(6,6)
    hist = Counter()
    missing = Counter()
    for t in reps:
        x = box.encode(t)
        assert box.decode(x) == t and not any(ls.moves(t,box.squares,[]))
        d = crossings(t)
        missing[tiebreaks(box,t)] += 1
        for weights,seed in trials():
            path = box.search(x,d,weights,seed)
            if path:
                assert path[0] == t and crossings(path[-1]) < d
                k = 0
                for u,v in zip(path,path[1:]):
                    trit = sum(p!=q for p,q in zip(u,v)) == 6
                    assert any(w==v for _,w in ls.moves(u,[] if trit else box.squares,
                                                         box.hexes if trit else []))
                    k += trit
                assert k in (1,2)
                hist[d,k] += 1
                break
        else:
            print('unknown',d,t.hex(),flush=True)
            hist[d,'unknown'] += 1
    print('uncertified SAT sample',sum(hist.values()),hist)
    print('missing tie-break paths by score index',missing)


if __name__ == '__main__':
    from sat_cut4 import seeds, orbit
    all_seeds = set(seeds(6,6,0))
    print('uncertified SAT',len(all_seeds),Counter(map(crossings,all_seeds)),flush=True)
    reps = []
    for t in sorted(all_seeds):
        if t in all_seeds:
            images = set(orbit(t,6))
            assert images <= all_seeds
            all_seeds -= images
            reps.append(t)
    run(reps)
