"""Uncertified SAT evidence only. Enumerate four-floor seeds with D>0 and at most f flips."""
from collections import Counter
from itertools import combinations, product
import sys

from pysat.card import CardEnc
from pysat.solvers import Cadical153
import landscape as ls
from cut4 import crossings


def seeds(a,b,f):
    n, _, _, squares, _ = ls.setup(a,b,4)
    var, incident = {}, [[] for _ in range(n)]
    clauses, flips = [], []
    for cycle in squares:
        ids = []
        for p,q in zip(cycle,cycle[1:]+cycle[:1]):
            edge = min(p,q),max(p,q)
            if edge not in var:
                var[edge] = len(var)+1
                incident[p].append(var[edge])
                incident[q].append(var[edge])
            ids.append(var[edge])
        flips.extend((ids[::2],ids[1::2]))
    for nb in incident:
        clauses.append(nb)
        clauses.extend([-u,-v] for u,v in combinations(nb,2))
    s = a*b
    clauses.append([var[p,p+s] for p in range(s,2*s)])
    flags = []
    for x,y in flips:
        if f:
            flags.append(len(var)+len(flags)+1)
            clauses.append([-x,-y,flags[-1]])
        else:
            clauses.append([-x,-y])
    if f:
        clauses.extend(CardEnc.atmost(flags,bound=f).clauses)
    with Cadical153(bootstrap_with=clauses) as solver:
        while solver.solve():
            model = set(solver.get_model())
            block = []
            t = bytearray(n)
            for (p,q),v in var.items():
                if v in model:
                    t[p],t[q] = q,p
                    block.append(-v)
            t = bytes(t)
            assert len(block)*2 == n and crossings(t) and sum(1 for _ in ls.moves(t,squares,[])) <= f
            yield t
            solver.add_clause(block)


def orbit(t,a):
    pos = [(i%a,(i//a)%a,i//(a*a)) for i in range(len(t))]
    def idx(x,y,z): return x+a*y+a*a*z
    for swap,rx,ry,rz in product(range(2),repeat=4):
        p = [idx(a-1-x if rx else x, a-1-y if ry else y, 3-z if rz else z)
             for x,y,z in pos]
        if swap:
            p = [idx(y,x,z) for x,y,z in map(pos.__getitem__,p)]
        u = bytearray(len(t))
        for i,j in enumerate(p):
            u[j] = p[t[i]]
        yield bytes(u)


def regression(a,b,f):
    squares = ls.setup(a,b,4)[3]
    want = {t for t in ls.tilings(a,b,4) if crossings(t)
            and sum(1 for _ in ls.moves(t,squares,[])) <= f}
    got = list(seeds(a,b,f))
    assert set(got) == want and len(got) == len(want)
    print(a,b,f,len(got),'matched brute force')


if __name__ == '__main__':
    if len(sys.argv) == 1:
        for f in range(2):
            regression(2,3,f)
            regression(2,4,f)
            regression(3,3,f)
    else:
        a,b,f,limit = map(int,sys.argv[1:])
        hist = Counter()
        for i,t in enumerate(seeds(a,b,f),1):
            hist[crossings(t)] += 1
            if i == limit:
                print('seed cap')
                break
        else:
            print('solver exhausted')
        print('uncertified SAT',sum(hist.values()),hist)
