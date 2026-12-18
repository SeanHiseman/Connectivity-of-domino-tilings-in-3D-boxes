"""Find short repairs of the eight-cycle with a prescribed exterior domino."""
from itertools import product
import json
from pathlib import Path
from verify24 import neighbors, patterns


A,B = [{tuple(x):tuple(y) for e in tiles for x,y in (e,e[::-1])}
       for tiles in json.loads(Path('logs/pair24.json').read_text())]
p = (1,21,2)
z = (2,21,1)
core = set()
x = p
while x not in core:
    core.add(x)
    x = (A if len(core)%2 else B)[x]
def dist(x):
    return min(sum(abs(i-j) for i,j in zip(x,y)) for y in core)


def local(extra,radius=2):
    # Freeze everything except the chosen pairs and the common pairs nearby.
    region = {x for x in A if dist(x)<=radius and dist(A[x])<=radius}
    E = {x:y for e in extra for x,y in (e,e[::-1])}
    assert not region & E.keys()
    region.update(E)
    even = sorted(x for x in region if sum(x)%2==0)
    odd = sorted(region-set(even))
    idx = {x:i for seq in [even,odd] for i,x in enumerate(seq)}
    start,goal = (bytes(idx[D[x] if x in D else E[x]] for x in even) for D in (A,B))
    moves = []
    for a in even:
        for c in patterns(a):
            if not region.issuperset(c) or a!=min(c[::2]):
                continue
            if len(c)==6 and any(sum(b)-6*min(b)!=3 for b in zip(*c)):
                continue
            fwd = tuple((idx[x],idx[y],idx[c[i*2-1]]) for i,(x,y) in enumerate(zip(c[::2],c[1::2])))
            moves.extend([fwd,tuple((x,b,a) for x,a,b in fwd)])
    fronts = [[start],[goal]]
    visited = [{start:None},{goal:None}]
    def trace(t,k):
        out = []
        while visited[k][t]:
            t,j = visited[k][t]
            out.append(j)
        return out
    while all(fronts):
        k = int(len(fronts[0])>len(fronts[1]))
        new = []
        for t in fronts[k]:
            for j,m in enumerate(moves):
                if all(t[x]==a for x,a,b in m):
                    u = bytearray(t)
                    for x,a,b in m:
                        u[x] = b
                    u = bytes(u)
                    if u in visited[k]:
                        continue
                    visited[k][u] = (t,j)
                    if u in visited[1-k]:
                        path = trace(u,0)[::-1]+[j^1 for j in trace(u,1)]
                        return [[(even[x],odd[b]) for x,a,b in moves[j]] for j in path]
                    new.append(u)
        fronts[k] = new
    raise RuntimeError('Local search failed',extra)


def exterior():
    # Reserve five parallel dominoes so we can realize all eight assignments
    # of the two missing cells by flipping zero, one or two squares.
    fixed = [((i,j,1),(i,j,2)) for i,j in [(1,22),(2,21),(1,23),(2,22),(3,21)]]
    rest = set(product(range(24),range(25),range(24)))-set(A)-{x for e in fixed for x in e}
    return fixed+fill(rest)


def fill(rest):
    mate = {}
    for x in sorted(rest):
        if sum(x)%2:
            continue
        queue = [x]
        previous = {}
        for v in queue:
            for w in neighbors(v):
                if w in rest and w not in previous:
                    previous[w] = v
                    if w not in mate:
                        while w is not None:
                            v = previous[w]
                            old = mate.get(v)
                            mate[w],mate[v] = v,w
                            w = old
                        break
                    queue.append(mate[w])
            else:
                continue
            break
        else:
            raise RuntimeError('No extension')
    return [(x,mate[x]) for x in sorted(rest) if not sum(x)%2]


def three_repairs():
    r = (3,19,2)
    return [local([(r,tuple(x+(i==d) for i,x in enumerate(r)))],5) for d in range(3)]


if __name__=='__main__':
    h = (1,22,1)
    right = (z,(3,21,1))
    cases = {'3':[(z,(2,21,2))], '2':[(z,(2,22,1))],
             '11':[right,(h,(2,22,1))], '12':[right,(h,(1,23,1))]}
    out = {'exterior':exterior(),'repairs':{k:local(extra) for k,extra in cases.items()}}
    Path('logs/extension24.json').write_text(json.dumps(out,separators=(',',':')))
    print('exterior dominoes',len(out['exterior']),'local lengths',{k:len(t) for k,t in out['repairs'].items()})
    routes = three_repairs()
    Path('logs/repairs24.json').write_text(json.dumps(routes,separators=(',',':')))
    print('repairs at (3,19,2)',list(map(len,routes)))
