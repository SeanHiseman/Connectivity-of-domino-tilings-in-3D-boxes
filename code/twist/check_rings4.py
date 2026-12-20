"""Exhaustive single-slab replay for an enclosing cycle. Run python -B check_rings4.py."""
from collections import Counter

from check_paths4 import Replay, monotone, strip, tiling
from paths4 import inside, projections, score


def ring_slabs(a,b):
    nb = [[j for j in range(a*b) if abs(i%a-j%a)+abs(i//a-j//a)==1] for i in range(a*b)]
    def rings(w):
        for q in nb[w[-1]]:
            if len(w)>=3 and q in nb[w[-3]]:
                continue
            # No three consecutive sides of a square, including across the join.
            if q==w[0] and len(w)>=6:
                if w[-2] not in nb[w[1]] and w[-1] not in nb[w[2]]:
                    yield w
            if q>w[0] and q not in w:
                yield from rings(w+[q])
    def visit(w,s):
        if len(w)%2==0 and w[0] not in nb[w[-1]]:
            yield w
        for q in nb[w[-1]]:
            if q in s and q not in w and (len(w)<3 or q not in nb[w[-3]]):
                yield from visit(w+[q],s)
    for i in range(a*b):
        if i%a==a-1 or i//a==b-1:
            continue
        for c in rings([i,i+1]):
            inner = {p for p in range(a*b) if p not in c and inside(c,p%a,p//a,a)}
            for h in inner:
                if (h%a+h//a)%2==0:
                    for w in visit([h],inner):
                        yield w,c


def advance(board,w,d):
    # Move the first step in direction d to the front of w.
    i = next(i for i in range(len(w)-1) if w[i+1]-w[i]==d)
    k = i
    while i>=2:
        w[i-2:i+2] = board.swap(0,w[i-2:i+2])
        i -= 2
    if i:
        board.corner(0,*w[:3])
    return k


def corner(board,p,c):
    a,s = board.a,board.s
    start,end = p[0],p[-1]
    assert monotone(p,a)
    assert min(i%a for i in c)==min(start%a,end%a)-1
    assert max(i%a for i in c)==max(start%a,end%a)+1
    assert min(i//a for i in c)==min(start//a,end//a)-1
    assert max(i//a for i in c)==max(start//a,end//a)+1
    e = 1 if end%a>=start%a else -1
    n = a if end//a>=start//a else -a
    A = start-e-n
    if board.t[A+s]!=A+e+s:
        e,n = n,e
    assert board.t[A+s]==A+e+s
    if c[(c.index(A)+1)%len(c)]!=A+e:
        c = c[::-1]
    c = c[c.index(A):]+c[:c.index(A)]
    for i in range(len(p)//2):
        P = start+i*(n+e)
        B,R = P-n,P+e
        assert p[2*i]==P and c[2*i+1:2*i+3]==[B,B+e]
        if R not in c:
            k = advance(board,p[2*i:],e)
            board.flip(P,R,B,B+e)
            board.flip(P,B,P-e,B-e)
            if i:
                board.vertical(0,P-e,P)
            else:
                board.vertical(0,B-e,B)
            return 'path',i,k
        assert c[2*i+3]==R and p[2*i+1]==P+n
        if R+n not in p:
            k = advance(board,c[2*i+3:],n)
            board.flip(P,P+n,R,R+n)
            board.flip(P,R,B,B+e)
            board.vertical(0,B+e,R)
            return 'cycle',i,k
        assert p[2*i+2]==R+n
    raise AssertionError((p,c))


def verify(a,b):
    board = Replay(a,b)
    hist = Counter()
    for p,c in ring_slabs(a,b):
        occupied = set(p+c)
        u = strip(p,occupied) or strip(c+c,occupied)
        for v in (c,c[1:]+c[:1]):
            slab = ([p],[v])
            board.t = tiling(a,b,[slab,slab])
            assert set(next(projections(board.t,a))[1][0])==set(c)
            old = score(board.t,a)[:2]
            board.nt = 0
            if u:
                board.shorten(0,u)
                hist['strip'] += 1
            else:
                hist[corner(board,p,v)] += 1
            assert board.nt<=1 and score(board.t,a)[:2]==(old[0],old[1]-2)
    print(a,b,sum(hist.values()),hist,flush=True)


if __name__ == '__main__':
    for a,b in ((4,5),(4,6),(5,5),(5,6),(6,6)):
        verify(a,b)
