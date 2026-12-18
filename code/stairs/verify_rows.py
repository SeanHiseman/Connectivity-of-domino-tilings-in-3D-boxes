"""Read 2-bit matching certificates. Reconstruct all rows in (level,k) coordinates.
No project imports. Check both alternating directions from one vertex.
"""
from math import comb
from pathlib import Path


def check(t,w,m,cert):
    # Count actual cells after dropping the corner k-i-j >= cut.
    cut = t-2*w+4
    rows = {}
    for l in range(t-1):
        for k in range(l+1):
            if k==0 and l>=t-3:
                continue
            if 2*k-l<cut:
                rows[l,k] = l-k+1
    top = {(t-1,k):m if k==2 else t-w-k for k in range(2,t-w)}
    black = sorted((p for p in rows if (t-p[0])%2==0),key=lambda p:(-p[0],p[1]))
    white = [(l-1,k) for l,k in black if k<l]
    assert set(white)==rows.keys()-set(black)
    labels = {}
    starts = set()
    size = 0
    for p in black:
        labels[p] = size
        starts.add(size)
        size += rows[p]
    buf = cert.read((size+3)//4)
    assert len(buf)==(size+3)//4
    # Directed arcs go from the matched black to other available blacks.
    graph = [None]*size
    reverse = [[] for _ in graph]
    sources = []
    index = 0
    for l,k in white+list(top):
        boundary = l==t-1
        width = top[l,k] if boundary else rows[l,k]
        for j in range(1,width+1):
            options = []
            for dl,dk in ((1,0),(-1,-1),(1,1),(-1,0)):
                p = (l+dl,k+dk)
                if p not in labels:
                    continue
                if dk:
                    token = j
                elif dl==1 or boundary:
                    token = j+1
                else:
                    token = min(j,width-1)
                assert 1<=token<=rows[p]
                options.append(labels[p]+token-1)
            choice = (buf[index//4]>>(2*(index%4)))&3
            y = options[choice]
            assert graph[y] is None
            graph[y] = options
            for z in options:
                reverse[z].append(y)
            index += 1
        if boundary:
            sources.append(y)
    assert index==size and None not in graph

    def reached(adj):
        queue = [sources[0]]
        seen = set(queue)
        for x in queue:
            for y in adj[x]:
                if y not in seen:
                    queue.append(y)
                    seen.add(y)
        return seen
    assert starts<=reached(reverse)
    assert set(sources)<=reached(graph)
    return size


def verify():
    if not __debug__:
        raise SystemExit('Use assertions.')
    totals = dict(passed=0,parameters=0,tokens=0,one=0,wide=0)
    with Path('logs/rows.bin').open('rb') as cert:
        for t in range(7,81):
            for w in range(3,t-3):
                n = t-w
                q = (t+1)**2//4-w*n-2*t+3
                if not 0<=q<=n-3:
                    continue
                m = n-q-2
                assert m!=2
                if w>n:
                    assert t-2*w+4<=-2
                    totals['wide'] += 1
                elif m==1:
                    totals['one'] += 1
                else:
                    totals['tokens'] += check(t,w,m,cert)
                    totals['passed'] += 1
                    totals['parameters'] += comb(w-1,2)
        assert not cert.read(1)
    print('through level 80',totals)
    print('All certificates matched. Every non-corner top white and every remaining black can be deleted together.')


if __name__=='__main__':
    verify()
