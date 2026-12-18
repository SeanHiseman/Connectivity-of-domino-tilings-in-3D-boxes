"""Check the apex construction on real regions by unrestricted lower matching."""
from itertools import product
from pathlib import Path
from math import comb
from apex import route
from verify24 import perfect
from verify_bridges24 import link


def test(t,a,b,gaps,extra):
    n = t-a-b
    r = (a,b,n)
    def row(i,k):
        return (i,t-i-k,k)
    def O(i):
        return (i,t-2-i,1)
    # Row 0 misses index 0. In row 1 leave the chosen O indices free.
    def fixed(d,e):
        M = {row(i,0):(i-1,t-i,0) for i in range(1,t+1)}
        for i in range(t):
            if i not in gaps:
                M[row(i,1)] = O(i-(gaps[0]<i<=d or gaps[1]<i<=e or i>gaps[2]))
        return M
    def placements(I):
        if not I:
            yield {}
            return
        i = I[0]
        for M in placements(I[1:]):
            for j in (i-1,i):
                v = (j,t-3-j,2)
                if j>=a and v[1]>=b and v not in M.values():
                    yield M|{row(i,2):v}
    choices = list(placements(extra))
    L = range(gaps[0],gaps[1])
    R = range(gaps[1],gaps[2])
    exits = [i for i in [*L,*R] if i<a or i>=t-b-1]
    def pair(i):
        return (i,R.start) if i in L else (L.start,i)
    dim = (t+1,t+1,t+2-t%2)
    box = set(product(*map(range,dim)))
    top = next(route(t,a,b,exits[0],0))
    del top[r]
    common = top|fixed(*pair(exits[0]))
    V = {x for x in box if sum(x)<t}|common.keys()|choices[0].keys()
    assert len(common)+len(extra)==(t+1)**2//4
    count = 0
    for i,M in enumerate(choices):
        if i:
            N = next(N for N in choices[:i] if sum(N[x]!=M[x] for x in M)==1)
            assert link(V,common|N,common|M)==2
            count += 1
    for axis in range(3):
        y = tuple(c+(axis==j) for j,c in enumerate(r))
        assert perfect(box-V-{r,y})
        region = V|{r,y}
        final = None
        for i in exits:
            F = fixed(*pair(i))|choices[0]
            path = list(route(t,a,b,i,axis))
            assert path[0][r]==y and path[0][row(i,2)]==O(i)
            for M,N in zip(path,path[1:]):
                assert link(region,F|M,F|N)
                count += 1
            if final is None:
                final = path[-1]
            assert path[-1]==final
        # Slide either free place while the strips have no exit.
        for segment in [L,R]:
            for j in segment[1:]:
                d,e = (j,R.start) if segment==L else (L.start,j)
                F = final|choices[0]
                assert link(region,F|fixed(d,e),F|fixed(d-(j in L),e-(j in R)))
                count += 1
    return f'box {dim} widths {a},{b} gaps {gaps} extra {extra} assignments {len(choices)} exits {exits} links {count} OK'


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Use assertions.')
    lines = []
    for case in [(15,2,1,(0,3,14),[2]),(16,2,1,(0,8,15),[2,5,6,13]),
                 (18,2,2,(0,7,17),[7]),(21,3,2,(0,8,20),[3,17])]:
        lines.append(test(*case))
        print(lines[-1],flush=True)
    totals = []
    for line in Path('logs/rows.txt').read_text().splitlines():
        if line.endswith('OK'):
            t,w,m = map(int,line.split()[:3])
            n = t-w
            totals.append((w-2)*(t+1)*(comb(t,3)-comb(n,3))*comb(n-1,n-2-m))
    lines.append(f'tileable parameter choices through t=80 including row variations: {sum(totals)}')
    print(lines[-1])
    Path('logs/apex.txt').write_text('\n'.join(lines)+'\n')
