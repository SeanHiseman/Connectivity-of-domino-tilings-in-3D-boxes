"""Standalone certificate checker. Run python verify_duplex.py [file]."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import sys


def connected(points):
    left = points.copy()
    stack = [left.pop()]
    while stack:
        x, y = stack.pop()
        for p in ((x+1,y), (x-1,y), (x,y+1), (x,y-1)):
            if p in left:
                left.remove(p)
                stack.append(p)
    assert not left


def decode(rows):
    a, b = len(rows[0]), len(rows)
    assert all(len(row) == a for row in rows)
    D, edges = set(), []
    for y, row in enumerate(reversed(rows)):
        for x, ch in enumerate(row):
            if ch == '.':
                continue
            D.add((x,y))
            if ch == '*':
                edges.append(((x,y,0), (x,y,1)))
            else:
                dx,dy = {'>':(1,0), '<':(-1,0), '^':(0,1), 'v':(0,-1)}[ch]
                z = (x+y)%2
                edges.append(((x,y,z), (x+dx,y+dy,z)))
    connected(D)
    connected(set(product(range(-1,a+1), range(-1,b+1))) - D)
    for x,y in product(range(a), range(b)):
        u = [(x+i,y+j) in D for i,j in ((0,0),(0,1),(1,1),(1,0))]
        assert not (u[0] == u[2] != u[1] == u[3])  # no corner pinches
    cells = {(x,y,z) for x,y in D for z in (0,1)}
    assert Counter(p for e in edges for p in e) == Counter(cells)
    return cells, {p:q for e in edges for p,q in (e,e[::-1])}


def adjacent(p,q):
    return sum(abs(a-b) for a,b in zip(p,q)) == 1


def winding(arrows, x, y):
    return sum(q[1]-p[1] for p,q in arrows
               if p[0] == q[0] > x and min(p[1],q[1]) == y)


def twist(cells, t, report=False):
    # Orient horizontal dominoes from even to odd cube. Integrate the
    # winding by crossing a ray at y+1/2 to the right of each jewel.
    arrows, jewels = [], []
    assert t.keys() == cells
    for p in cells:
        q = t[p]
        assert t[q] == p and adjacent(p,q)
        if sum(p)%2 == 0:
            if p[2] == q[2]:
                arrows.append((p,q))
            else:
                jewels.append(p[:2])
    types = Counter(((-1)**(x+y), winding(arrows,x,y)) for x,y in jewels)
    if report:
        print('jewels by (colour, winding)', types)
    total = sum(s*k*n for (s,k),n in types.items())
    # Independently sum the projected cross products of the two floors.
    four = 0
    for x,y,z in cells:
        if z or t[x,y,0][2]:
            continue
        a,b,_ = t[x,y,0]
        c,d,_ = t[x,y,1]
        four += (a-x)*(d-y) - (b-y)*(c-x)
    assert four == 4*total
    return total


def moves(cells, t):
    # k dominoes on a square, or three on a cube minus opposite corners.
    for p in cells:
        for axes in ((0,1),(0,2),(1,2),(0,1,2)):
            block = {tuple(x+d for x,d in zip(p,bits))
                     for bits in product(*(range(2) if i in axes else range(1) for i in range(3)))}
            if len(axes) == 2:
                supports = [block]
            else:
                supports = [block-{a,b} for a,b in combinations(block,2)
                            if all(x != y for x,y in zip(a,b))]
            for S in supports:
                if not S <= cells or any(t[q] not in S for q in S):
                    continue
                u = t.copy()
                for q in S:
                    u[q], = [r for r in S if r != t[q] and adjacent(q,r)]
                yield len(S)//2, u


def check_rectangle(cells, t):
    a,b = (max(p[i] for p in cells)+1 for i in range(2))
    box = set(product(range(a),range(b),range(2)))
    extended = dict(t)
    extended.update({(x,y,z):(x,y,1-z) for x,y,z in box-cells})

    def area(u):
        arrows = [(p,q) for p,q in u.items() if sum(p)%2 == 0 and p[2] == q[2]]
        return sum(abs(winding(arrows,x,y)) for x in range(a-1) for y in range(b-1))

    w = twist(box,extended)
    A = area(extended)
    steps = Counter((k,twist(box,u)-w,area(u)-A) for k,u in moves(box,extended))
    print('rectangle',a,b,'twist',w,'absolute winding sum',A,'moves',steps)
    assert (w,A) == (1,164)
    assert steps == {(2,0,0):160, (3,-1,1):16, (3,1,1):16, (3,1,-1):12}


def shorter(rows, k):
    # Cut out k pairs of central diagonals and translate the top-left part.
    points = {}
    for y,row in enumerate(reversed(rows)):
        for x,ch in enumerate(row):
            if ch == '.' or -7 < x-y <= -7+2*k:
                continue
            if x-y <= -7:
                points[x+k,y-k] = ch
            else:
                points[x,y] = ch
    return [''.join(points.get((x,y),'.') for x in range(len(rows[0]))) for y in reversed(range(len(rows)))]


if __name__ == '__main__':
    rows = Path(sys.argv[1] if len(sys.argv)>1 else 'duplex.txt').read_text().splitlines()
    cells, t = decode(rows)
    w = twist(cells,t,report=True)
    steps = Counter((k, twist(cells,u)-w) for k,u in moves(cells,t))
    print(len(cells)//2, 'base cells, twist', w, 'moves by (dominoes, change)', steps)
    assert w > 0 and steps and set(steps) == {(3,1)}
    if len(sys.argv) == 1:
        assert (len(cells),w,steps[(3,1)]) == (306,1,28)
        check_rectangle(cells,t)
        for k in range(1,6):
            cells, t = decode(shorter(rows,k))
            assert len(cells) == 2*(153-13*k) and twist(cells,t) == 1-k
            assert Counter((n,twist(cells,u)-(1-k)) for n,u in moves(cells,t)) == {(3,1):28-2*k}
        print('five shorter versions checked')
