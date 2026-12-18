"""Find a walk between the two layer-24 examples away from the eight-cycle.

Work from both ends. Prefer moves that decrease the number of disagreements
and discourage immediate reversals. Only the verified walk is used in the proof.
"""
from itertools import combinations, product
from collections import defaultdict, Counter
from pathlib import Path
import json, random, time


def patterns(region):
    for x in sorted(region):
        for i,j in combinations(range(3),2):
            y,z,w = [tuple(a+(k in axes) for k,a in enumerate(x))
                     for axes in ((i,),(i,j),(j,))]
            if y in region and z in region and w in region:
                yield (x,y,z,w)
    for x in product(*(range(max(a)+1) for a in zip(*region))):
        for u in product((0,1),repeat=2):
            # The two omitted corners are x and its opposite, with x first in axis 0.
            delta = (1,1-2*u[0],1-2*u[1])
            m = [tuple(a + delta[k]*(k in axes) for k,a in enumerate(x))
                 for axes in ((0,),(0,1),(1,),(1,2),(2,),(0,2))]
            if set(m)<=region:
                yield tuple(m)


def data():
    A,B = [{tuple(x):tuple(y) for e in tiles for x,y in (e,e[::-1])}
           for tiles in json.loads(Path('logs/pair24.json').read_text())]
    small = set()
    x = (1,21,2)
    while x not in small:
        small.add(x)
        x = (A if len(small)%2 else B)[x]
    R = set(A)-small
    E = sorted(x for x in R if sum(x)%2==0)
    O = sorted(R-set(E))
    index = {x:i for seq in (E,O) for i,x in enumerate(seq)}
    maps = [[index[t[x]] for x in E] for t in (A,B)]
    edges = defaultdict(list)
    moves = []
    for p in patterns(R):
        if sum(p[0])%2:
            p = p[1:]+p[:1]
        for v in (p,p[:1]+p[:0:-1]):
            triples = [(index[v[j]], index[v[j+1]], index[v[j-1]]) for j in range(0,len(v),2)]
            for a,b,c in triples:
                edges[a,b].append(len(moves))
            moves.append(triples)
    return E,O,maps,edges,moves


def cancel(steps):
    # The only alternative pairing on a given square or trit is its inverse.
    # Two such moves cancel if everything between them misses their cells.
    out = []
    stacks = defaultdict(list)
    for step in steps:
        cells = frozenset(v for e in step for v in e)
        last = {stacks[v][-1] if stacks[v] else None for v in cells}
        i = next(iter(last))
        if len(last)==1 and i is not None and cells==out[i][0]:
            out[i] = None
            for v in cells:
                stacks[v].pop()
        else:
            for v in cells:
                stacks[v].append(len(out))
            out.append((cells,step))
    return [pair[1] for pair in out if pair]


def search():
    E,O,maps,edges,moves = data()
    T = [t.copy() for t in maps]
    rng = random.Random(10)
    mismatch = {i for i,(a,b) in enumerate(zip(*T)) if a!=b}
    traces = [[],[]]
    end = time.monotonic()+60
    it = 0
    recent = {}
    while mismatch and time.monotonic()<end:
        it += 1
        options = []
        for side,(t,u) in enumerate((T,T[::-1])):
            possible = {j for i in mismatch for j in edges[i,t[i]]}
            for j in sorted(possible):
                move = moves[j]
                if all(t[a]==b for a,b,c in move):
                    gain = sum((u[a]==c)-(u[a]==b) for a,b,c in move)
                    score = gain+rng.random()*.8
                    if recent.get((side,j),0)>=it:
                        score -= 4
                    options.append((score,side,j))
        if not options:
            break
        _,side,j = max(options)
        recent[side,j^1] = it+rng.randint(5,19)
        traces[side].append(j)
        for a,b,c in moves[j]:
            T[side][a] = c
            if c==T[1-side][a]:
                mismatch.remove(a)
            else:
                mismatch.add(a)
    if mismatch:
        raise RuntimeError('Interior search did not finish')
    steps = traces[0]+[i^1 for i in traces[1][::-1]]
    return cancel([[(E[a],O[c]) for a,b,c in moves[j]] for j in steps])


if __name__=='__main__':
    path = search()
    print('inside',len(path),'moves by domino count',dict(Counter(map(len,path))))
    Path('logs/inside24.json').write_text(json.dumps(path,separators=(',',':')))
