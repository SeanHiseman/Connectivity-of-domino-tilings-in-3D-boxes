"""Generate projected paths across the components of a pair of strips."""


def down(x,d):
    return tuple(c-(i==d) for i,c in enumerate(x))


def strip(t,a,b):
    return {(i,t-k-i,k) for k in range(2,t-a-b+2) for i in range(t-k+1)
            if i<a or t-k-i<b}


def routes(t,a,b,e,short):
    X = strip(t,a,b)
    r = (a,t-a-2,2)
    s = down(r,1)
    g = e+1 if short else t-b-1

    E = {}
    for i in range(t-1):
        if i not in (e,e+1):
            u = (i,t-1-i,1)
            E[u] = down(u,0 if e+2<=i<=g else 1)

    def end(idx):
        # Constant outgoing index along the chosen side except in row 2.
        for x in sorted(X):
            i,j,k = x
            if idx==t-b-1:
                d = 1 if i<a else (2 if j==b-1 else 0)
            elif i>=a:
                d = 0
            else:
                out = idx if k==2 else a-1
                d = 1 if i<out else (2 if i==out else 0)
            yield x,down(x,d)

    def via_E(y):
        u = down(y,2)
        M = E|dict(end(e))|{r:y}
        goal = dict(end(g))
        yield M.copy()
        M[r],M[u] = (M[u] if M[u]==down(r,2) else s),y
        yield M.copy()
        if M[r]!=s:
            M[r] = s
            yield M.copy()
        inverse = {v:x for x,v in goal.items()}
        x = (g,t-2-g,2)
        while True:
            hole,M[x] = M[x],goal[x]
            yield M.copy()
            if x==(e,t-2-e,2):
                break
            x = inverse[hole]
        if E[u]==down(r,2):
            M[r] = E[u]
            yield M.copy()
        M[u],M[r] = E[u],y
        yield M.copy()

    def via_X(y,k0,idx):
        u = down(y,0)
        Z = {x:down(x,0 if x[0]>=a else (2 if x[0]==a-1 and x[2]>k0 else 1))
             for x in X-{u}}
        back = {v:x for x,v in Z.items()}
        v = down(u,2 if idx==a-1 else 1)
        target = (idx,t-2-idx,2)
        # Walk from the vacant place to the exit along the inverse of Z.
        moves = []
        hole = v
        while True:
            x = back[hole]
            i,j,k = x
            if x==target or i>=a:
                d = 2
            elif idx==t-b-1:
                d = 1
            else:
                d = 0 if i>idx else 2
            hole = down(x,d)
            moves.append((x,hole))
            if x==target:
                break
            assert len(moves)<len(X)
        M = E|Z|dict(moves)|{u:v,r:y}
        yield M.copy()
        M[u],M[r] = y,(s if k0==3 and v==down(u,1) else v)
        yield M.copy()
        if M[r]!=s:
            M[r] = s
            yield M.copy()
        for x,_ in moves:
            M[x] = Z[x]
            yield M.copy()

    for d in range(3):
        y = tuple(n+(i==d) for i,n in enumerate(r))
        if d==0 or (short and d==1):
            path = list(via_E(y))
        else:
            A,B = (list(via_X(y,d+1,idx)) for idx in (e,g))
            assert A[-1]==B[-1]
            path = A+B[-2::-1]
        yield r,y,path
