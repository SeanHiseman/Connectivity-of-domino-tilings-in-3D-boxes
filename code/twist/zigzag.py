"""Independent certificates for 2 x b x 4. No component or SAT code."""
from itertools import product


def det(u,v):
    return u[0]*v[1]-u[1]*v[0]


def delta(p,q):
    return tuple(y-x for x,y in zip(p,q))


def verify_local():
    # Projection onto (y,z). Test all possible partner directions on the
    # untouched floor, allowing external partners even at a box boundary.
    steps = [(1,0),(-1,0),(0,1),(0,-1)]
    square = [(0,0),(1,0),(1,1),(0,1)]
    checked = 0
    for dirs in product(steps,repeat=4):
        mates = [(y+u,z+v) for (y,z),(u,v) in zip(square,dirs)]
        if any(q in square and mates[square.index(q)] != p
               for p,q in zip(square,mates)):
            continue
        before = sum(det(delta(p,square[i^1]),dirs[i]) for i,p in enumerate(square))
        after = sum(det(delta(p,square[3-i]),dirs[i]) for i,p in enumerate(square))
        assert before == after
        checked += 1
    # At a bend p with directions u,v the opposite q is an x domino.
    # The free partners at r=p+u and s=p+v must go outside.
    trits = 0
    for u,v in product(steps,repeat=2):
        if not det(u,v):
            continue
        nu,nv = tuple(-i for i in u),tuple(-i for i in v)
        for top_r,bottom_s in product((u,nv),(v,nu)):
            before = det(u,v)+det(nu,top_r)+det(bottom_s,nv)
            after = det(nv,nu)+det(v,top_r)+det(bottom_s,u)
            assert after-before == -4*det(u,v)
            trits += 1
    print('local checks',checked,trits)


def certificate(b):
    # Walk east along z=1 with detours into z=0. Return along z=2.
    def rail(z):
        path = []
        for y in range(b):
            if y%4 == z and 0<y<b-1:
                path.extend([(y-1,3*z-3),(y,3*z-3),(y+1,3*z-3)])
            else:
                path.append((y,z))
        return path

    cycle = rail(1)+rail(2)[::-1]
    assert len(set(cycle)) == len(cycle) and len(cycle)%2 == 0
    t = {}
    def pair(p,q):
        t[p],t[q] = q,p
    for i,(p,q) in enumerate(zip(cycle,cycle[1:]+cycle[:1])):
        pair((i%2,*p),(i%2,*q))
    sites = list(product(range(b),range(4)))
    for p in sites:
        if (0,*p) not in t:
            pair((0,*p),(1,*p))

    def measure():
        assert len(t)==8*b and all(t[q]==p and sum(map(abs,delta(p,q)))==1
                                   for p,q in t.items())
        d = sum(t[x,y,1] == (x,y,2) for x in range(2) for y in range(b))
        w = sum(det(delta(p,t[0,*p][1:]),delta(p,t[1,*p][1:])) for p in sites)
        assert w%4==0
        return d,w//4

    def encode():
        def index(p):
            x,y,z = p
            return x+2*(y+b*z)
        values = [index(t[x,y,z]) for z in range(4) for y in range(b) for x in range(2)]
        return bytes(values) if len(values)<=256 else tuple(values)

    path = [encode()]
    def move(*points):
        # The selected cells form an induced square or a chordless hexagon.
        cells = set(points)
        assert len(cells) in (4,6) and all(t[p] in cells for p in cells)
        new = {}
        for p in cells:
            q, = [q for q in cells if q!=t[p] and sum(map(abs,delta(p,q)))==1]
            new[p] = q
        d,w = measure()
        t.update(new)
        e,v = measure()
        assert abs(w-v)==(len(cells)==6) and (len(cells)==4 or d==e)
        path.append(encode())

    k = sum(y%4 in (1,2) for y in range(1,b-1))
    d,w = measure()
    assert d==2 and abs(w)==k
    for y in range(1,b-1):
        z = y%4
        if z not in (1,2):
            continue
        h = 3*z-3
        p,q = (y-1,h),(y,z)
        move((0,*p),(1,*p),t[0,*p],t[1,*p],(0,*q),(1,*q))
        x, = [x for x in range(2) if t[x,*q]==(x,y,h)]
        move((x,y,h),(x,y,z),(x,y+1,h),(x,y+1,z))
        move(*product(range(2),(y,y+1),(h,)))
        assert measure()[0]==2
    for y in range(b-2):
        x, = [x for x in range(2) if t[x,y,1]==(x,y+1,1)]
        move(*product((x,),(y,y+1),(1,2)))
        move(*product(range(2),(y,),(1,2)))
    x, = [x for x in range(2) if t[x,b-2,1]==(x,b-2,2)]
    move(*product((x,),(b-2,b-1),(1,2)))
    assert measure()==(0,0)
    return path,k


if __name__ == '__main__':
    verify_local()
    for b in range(3,33):
        path,k = certificate(b)
        print(b,k,len(path)-1)
