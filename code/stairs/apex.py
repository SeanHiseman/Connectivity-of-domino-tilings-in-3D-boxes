"""From one exit to a common matching with no exit, using the apex."""
from strip_paths import down, strip


def route(t,a,b,e,axis):
    n = t-a-b
    r = (a,b,n)
    s = down(r,2)
    y = tuple(c+(j==axis) for j,c in enumerate(r))
    left = e<a
    # On axis 3 use the top cell of the exiting side. On axes 1 and
    # 2 the cell is in row n and its side is fixed by the axis.
    u = down(y,(0 if left else 1) if axis==2 else 1-axis)
    X = strip(t,a,b)
    M = {r:y}
    Z = {r:s,u:y}
    for x in X:
        i,j,k = x
        side = i<a
        d = int(side)
        rim = (i==a-1 if side else j==b-1)
        if x!=u:
            Z[x] = down(x,2 if axis!=2 and k==n+1 and side==(u[0]<a) and rim else d)
        if side==left:
            idx = i if left else j
            out = (e if left else t-2-e) if k==2 else (a-1 if left else b-1)
            if idx==out:
                d = 2
            elif idx>out:
                d = 1-d
        M[x] = down(x,d)
    yield M.copy()
    hole = M[u]
    M[u],M[r] = y,(s if axis!=2 and hole==down(u,2) else hole)
    yield M.copy()
    if M[r]!=s:
        M[r] = s
        yield M.copy()
    inverse = {v:x for x,v in Z.items()}
    for _ in X:
        x = inverse[hole]
        hole,M[x] = M[x],hole
        yield M.copy()
        if hole[2]==1:
            break
    assert M==Z
    if axis==2 and not left:
        # Change the partner of y to the left cell of row h.
        l = down(y,0)
        M[u],M[l] = M[l],y
        yield M.copy()
