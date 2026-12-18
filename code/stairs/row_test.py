"""A sufficient Hall test for the lower region in STRIPS.md. Python only."""
from pathlib import Path
from time import monotonic


def graph(t,w):
    n = t-w
    q = (t+1)**2//4-w*n-2*t+3
    m = n-2-q
    assert 3<=w<=n and n>=4 and 1<=m<=n-2
    # Each black row has one more token than its paired internal white row.
    rows = {(u,v):t-u-v for u in range(1,t//2+1)
            for v in range(max(2,u),min(n+1,t-u)+1)}
    base = {}
    size = 0
    for p,k in rows.items():
        base[p] = size
        size += k+1
    edges = []
    for (u,v),k in rows.items():
        for i in range(k):
            # Zero-based tokens. The two lateral shadows go up and down in level.
            out = [base[u,v]+i+1]
            for p in [(u+1,v),(u,v+1)]:
                if p in base:
                    out.append(base[p]+i)
            if (u+1,v+1) in base:
                out.append(base[u+1,v+1]+min(i,k-2))
            edges.append(out)
    for v in range(2,n):
        for i in range(m if v==2 else n-v):
            edges.append([base[1,v]+i,base[1,v+1]+i+1])
        if v==2:
            source = len(edges)-1
    assert size==len(edges)
    return edges,source,base


def match(edges):
    # Successive shortest augmenting paths, from unmatched whites.
    size = len(edges)
    left = [-1]*size
    right = [-1]*size
    def visit(x):
        depth = level[x]
        level[x] = -1
        for y in edges[x]:
            z = right[y]
            if (z<0 and depth==last) or (z>=0 and level[z]==depth+1 and visit(z)):
                left[x],right[y] = y,x
                return True
        return False

    while True:
        roots = [x for x,v in enumerate(left) if v<0]
        if not roots:
            assert sorted(left)==list(range(size))
            assert all(y in edges[x] for x,y in enumerate(left))
            return left
        level = [-1]*size
        for x in roots:
            level[x] = 0
        queue = roots.copy()
        last = size
        for x in queue:
            if level[x]>=last:
                break
            for y in edges[x]:
                z = right[y]
                if z<0:
                    last = level[x]
                elif level[z]<0:
                    level[z] = level[x]+1
                    queue.append(z)
        if last==size:
            assert len({y for x in queue for y in edges[x]})<len(queue)
            return None
        for x in roots:
            visit(x)


def reachable(edges,M,s):
    out = [[] for _ in edges]
    for x,ys in enumerate(edges):
        if x!=s:
            for y in ys:
                out[y].append(M[x])
    queue = [M[s]]
    seen = {M[s]}
    for y in queue:
        for v in out[y]:
            if v not in seen:
                queue.append(v)
                seen.add(v)
    return seen


def test(t,w,cert):
    n = t-w
    m = n-2-((t+1)**2//4-w*n-2*t+3)
    edges,s,base = graph(t,w)
    M = match(edges)
    if M is None:
        assert m==1
        return f'{t} {w} {m} {len(edges)} no matching'
    # A choice among at most four neighbors for each white token.
    buf = bytearray((len(M)+3)//4)
    for i,y in enumerate(M):
        buf[i//4] |= edges[i].index(y)<<(2*(i%4))
    cert.write(buf)
    V = reachable(edges,M,s)
    missing = [p for p,v in base.items() if v not in V]
    if missing:
        return f'{t} {w} {m} {len(edges)} missing {len(missing)} first {missing[:3]}'
    return f'{t} {w} {m} {len(edges)} reached {len(V)} OK'


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Use assertions.')
    start = monotonic()
    with Path('logs/rows.txt').open('w') as log, Path('logs/rows.bin').open('wb') as cert:
        for t in range(8,81):
            for w in range(3,t//2+1):
                if 0<=(t+1)**2//4-w*(t-w)-2*t+3<=t-w-3:
                    line = test(t,w,cert)
                    print(line,flush=True)
                    print(line,file=log,flush=True)
                    if monotonic()-start>960:
                        raise SystemExit('time limit')
