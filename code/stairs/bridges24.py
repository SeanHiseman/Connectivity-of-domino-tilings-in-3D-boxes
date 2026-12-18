"""Projected walks for the five exits at level 24. Export top partners only."""
import json
from pathlib import Path
from local24 import A, fill

C = {x for x in A if sum(x)==24}
X = {x for x in C if 2<=x[2]<=19 and min(x[:2])<3}
Y = {x for x in A if sum(x)==23 and 2<=x[2]<=19 and min(x[:2])<3}
r,s = (3,19,2),(3,18,2)
left,right = (1,21,2),(20,2,2)


def outside(x):
    return x[:2]+(1,)


def common(y):
    # E leaves indices 1 and 20 unused. Keep the three extra cells as in A.
    D = {x:A[x] for x in C-X}
    for i in range(3,21):
        D[i,23-i,1] = (i-1,23-i,1)
    return D|{r:y}


def first():
    y,u = (4,19,2),(4,19,1)
    M = common(y)|dict(fill((X-{left})|Y))|{left:outside(left)}
    goal = dict(fill((X-{right})|Y))|{right:outside(right)}
    yield M.copy()
    M[r],M[u] = M[u],y
    yield M.copy()
    M[r] = s
    yield M.copy()
    # Create two exits, move the freed place along the alternating path,
    # then close the old exit. Ignore disjoint alternating cycles.
    nxt = {g:x for x,g in goal.items()}
    x = right
    while True:
        hole,M[x] = M[x],goal[x]
        yield M.copy()
        if x==left:
            break
        x = nxt[hole]
    M[r] = (3,19,1)
    yield M.copy()
    M[u],M[r] = M[r],y
    yield M.copy()


def to_middle(y,u,v,e):
    # With u removed we can fill Y exactly. Trace a path back from the
    # desired exit to v, the place that u used before its move to y.
    D = dict(fill((X-{u})|Y))
    alt = dict(fill((X-{u,e})|(Y-{v})))|{e:outside(e)}
    back = {g:x for x,g in D.items()}
    path = []
    hole = v
    while True:
        x = back[hole]
        path.append(x)
        if x==e:
            break
        hole = alt[x]
    M = common(y)|D|{u:v}
    for x in path:
        M[x] = alt[x]
    yield M.copy()
    M[u],M[r] = y,(v if u[2]==2 else s)
    yield M.copy()
    if M[r]!=s:
        M[r] = s
        yield M.copy()
    for x in path:
        M[x] = D[x]
        yield M.copy()


def bridges():
    yield list(first())
    for y,u,v in [((3,20,2),(2,20,2),(2,19,2)),((3,19,3),(2,19,3),(2,18,3))]:
        a,b = (list(to_middle(y,u,v,e)) for e in (left,right))
        assert a[-1]==b[-1]
        yield a+b[-2::-1]


if __name__=='__main__':
    paths = []
    for chain in bridges():
        changes = []
        previous = {}
        for M in chain:
            changes.append([(x,M[x]) for x in sorted(M) if M[x]!=previous.get(x)])
            previous = M
        paths.append(changes)
    Path('logs/bridges24.json').write_text(json.dumps(paths,separators=(',',':')))
    print('projected lengths',[len(w)-1 for w in paths])
