"""Four-floor flip components, their middle minima and trit graph. python cut4.py a b [brute]"""
from collections import Counter, defaultdict
from functools import cache
import sys

import landscape as ls
from count import count


def crossings(t):
    s = len(t)//4
    return sum(t[i] == i+s for i in range(s, 2*s))


def objective(t,a):
    s = len(t)//4
    rows = [i//a for i in range(s) if t[i+s] == i+2*s]
    outer = sum(t[i] == i+s for j in (0,2) for i in range(j*s,(j+1)*s))
    return len(rows),sum(rows),outer,-outer


def minima(scores):
    d = min(v[0] for v in scores)
    return tuple(map(min,zip(*(v for v in scores if v[0]==d))))


def brute(a, b):
    _, _, _, squares, hexes = ls.setup(a,b,4)
    todo = set(ls.tilings(a,b,4))
    rep, stats = {}, {}
    while todo:
        stack = [todo.pop()]
        group = set(stack)
        while stack:
            for _, u in ls.moves(stack.pop(), squares, []):
                if u in todo:
                    todo.remove(u)
                    stack.append(u)
                    group.add(u)
        r = min(group)
        stats[r] = len(group), minima([objective(t,a) for t in group])
        for t in group:
            rep[t] = r
    edges = {tuple(sorted((r,rep[u]))) for t,r in rep.items()
             for _,u in ls.moves(t, [], hexes)}
    return stats, edges


def profile(a, b, probes=None, layers=None):
    n, pos, _, squares, hexes = ls.setup(a,b,4)
    # Sweep along y, assigning one white partner at a time to each black cube.
    black = sorted((i for i,p in enumerate(pos) if sum(p)%2 == 0),
                   key=lambda i: (pos[i][1],pos[i][0],pos[i][2]))
    order = {p:i for i,p in enumerate(black)}
    nb = [[q for q,v in enumerate(pos) if sum(abs(x-y) for x,y in zip(pos[p],v)) == 1]
          for p in black]
    required = [0]
    for i in range(len(black)):
        future = {q for row in nb[i+1:] for q in row}
        required.append(sum(1<<q for q in range(n) if q not in order and q not in future))

    @cache
    def choices(i, used):
        if i == len(black):
            return (None,)
        return tuple(q for q in nb[i] if not used >> q & 1
                     and not required[i+1] & ~(used | (1<<q))
                     and choices(i+1, used | (1<<q)))

    # A move is two lists of choices on its black cubes. After the last
    # difference its label is empty for flips and (-1,) for trits.
    start = [[] for _ in black]
    for c in squares+hexes:
        steps = sorted((order[p],c[j-1],c[(j+1)%len(c)])
                       for j,p in enumerate(c) if p in order)
        start[steps[0][0]].append(tuple(steps) + ((-1,) if len(c)==6 else ()))

    # Each secondary minimum is independent, conditional on minimum D.
    states = [(0,1,(0,0,0,0),bytes(n))]
    links = {}
    for i,p in enumerate(black):
        child, rows = [], []
        for used,w,d,t in states:
            ch = {}
            for q in choices(i,used):
                ch[q] = len(rows)
                u = bytearray(t)
                u[p],u[q] = q,p
                score = d
                if abs(p-q) == a*b:
                    m,y,lo,neg = d
                    if min(pos[p][2],pos[q][2]) == 1:
                        score = m+1,y+pos[p][1],lo,neg
                    else:
                        score = m,y,lo+1,neg-1
                rows.append((used | (1<<q), w, score, bytes(u)))
            child.append(ch)
        parent = list(range(len(rows)))
        pending = defaultdict(set)
        for label in start[i]:
            _,u,v = label[0]
            pending[label[1:]].update((c[u],c[v]) for c in child if u in c and v in c)
        for label,pairs in links.items():
            if label[0] != -1 and label[0][0] == i:
                _,u,v = label[0]
                out = pending[label[1:]]
                for x,y in pairs:
                    l,r = child[x],child[y]
                    if u in l and v in r:
                        out.add((l[u],r[v]))
            else:
                out = pending[label]
                for x,y in pairs:
                    l,r = child[x],child[y]
                    for q in l:
                        if q in r:
                            out.add((l[q],r[q]))
        for x,y in pending.pop((), ()):
            parent[ls.find(parent,x)] = ls.find(parent,y)
        states, index, new = [], {}, []
        for j,(used,w,d,t) in enumerate(rows):
            k = index.setdefault(ls.find(parent,j),len(states))
            new.append(k)
            if k == len(states):
                states.append(rows[j])
            else:
                mask,v,e,r = states[k]
                assert mask == used
                states[k] = used,w+v,minima((d,e)),min(t,r)
        if probes:
            for t,k in probes.items():
                probes[t] = new[child[k][t[p]]]
        if layers is not None:
            layers.append((p,[{q:new[j] for q,j in ch.items()} for ch in child]))
        links = {label:{(new[x],new[y]) for x,y in pairs}
                 for label,pairs in pending.items() if pairs}
    choices.cache_clear()
    assert set(links) <= {(-1,)}
    if probes:
        for t,k in probes.items():
            probes[t] = states[k][3]
    stats = {t:(w,d) for _,w,d,t in states}
    edges = {tuple(sorted((states[x][3],states[y][3]))) for x,y in links.get((-1,),())}
    return stats, edges


def distances(stats, edges, tie=0):
    adj = defaultdict(set)
    for x,y in edges:
        adj[x].add(y)
        adj[y].add(x)
    score = {x:(m[0],m[tie]) for x,(_,m) in stats.items()}
    for d in sorted({m for m in score.values() if m[0]}):
        todo = [x for x,m in score.items() if m < d]
        dist = dict.fromkeys(todo,0)
        for x in todo:
            for y in adj[x]:
                if y not in dist:
                    dist[y] = dist[x]+1
                    todo.append(y)
        for t,m in score.items():
            if m == d:
                exact = any(score[z] < d for y in adj[t] for z in adj[y])
                yield t, dist.get(t), exact


def check(a,b,compare=False):
    stats, edges = profile(a,b)
    total = sum(w for w,d in stats.values())
    assert total == count(a,4,b)
    if compare:
        assert (stats,edges) == brute(a,b)
    print(a,b,total,len(stats),'components',len(edges),'edges', 'brute' if compare else '')
    print('m, distance, exactly two:',Counter((stats[t][1][0],k,e) for t,k,e in distances(stats,edges)))
    for j,name in enumerate(('min row sum','min outer','max outer'),1):
        print(name,Counter(k for t,k,e in distances(stats,edges,j)))
    return stats,edges


if __name__ == '__main__':
    check(int(sys.argv[1]),int(sys.argv[2]),'brute' in sys.argv)
