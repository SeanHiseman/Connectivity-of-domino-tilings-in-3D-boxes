"""Check cycle obstructions on at most 17 sites. Run with Python 3 and assertions enabled."""
import sys
from itertools import permutations, product
from cycle_cert import certificate

if not __debug__:
    raise RuntimeError('This proof check requires assertions')
sys.setrecursionlimit(30000)


def adjacent(p):
    x,y,z = p
    return ((x+1,y,z), (x-1,y,z), (x,y+1,z), (x,y-1,z), (x,y,z+1), (x,y,z-1))


def normalize(sites):
    x,y,z = map(min, zip(*sites))
    return frozenset((a-x,b-y,c-z) for a,b,c in sites)


def images(shape):
    for a,b,c in permutations(range(3)):
        for x,y,z in product((-1,1),repeat=3):
            yield frozenset((x*u[a],y*u[b],z*u[c]) for u in shape)


def shapes(length):
    # Every cycle turns. Place one corner and its two neighbors.
    start, tip, end = (0,0,0), (1,0,0), (0,1,0)
    used = {start,tip,end}
    seen = set()

    def extend(p):
        remaining = length - len(used)
        if sum(abs(x-y) for x,y in zip(p,end)) > remaining+1:
            return
        if end in adjacent(p):
            if remaining:
                return
            shape = normalize(used)
            if shape not in seen:
                seen.update(normalize(list(h)) for h in images(shape))
                yield shape
            return
        for q in adjacent(p):
            if q in used:
                continue
            if any(t in used and t != p and t != end for t in adjacent(q)):
                continue
            used.add(q)
            yield from extend(q)
            used.remove(q)

    yield from extend(tip)


def connected_case(dims):
    a,b,c = sorted(dims)
    return a <= 2 or (a == 3 and b <= 7) or (a == 4 and b <= 5)


def check(cycles):
    shape = frozenset.union(*cycles)
    high = tuple(map(max,zip(*shape)))
    if 0 in high:
        return  # Planar cap
    limit = 2*len(shape)-2
    checked = set()
    tiled = []

    def visit(padding):
        if padding in checked:
            return
        checked.add(padding)
        lo = tuple(-a for a in padding[::2])
        hi = tuple(a+b for a,b in zip(high,padding[1::2]))
        dims = tuple(b-a+1 for a,b in zip(lo,hi))
        if max(dims) > limit or all(n%2 for n in dims):
            return
        if any(all(d >= c and (d-c)%2 == 0 for c,d in zip(small,padding))
               for small in tiled):
            return

        cut, data = certificate(cycles, lo, hi, connected_case(dims))
        def inside(p):
            return all(l <= x <= h for l,x,h in zip(lo,p,hi))

        if cut == 'hall':
            # Check the strict Hall inequality. Every larger tileable box
            # must expose a new neighbor through at least one touched face.
            side = set(data)
            assert side.isdisjoint(shape) and all(inside(p) for p in side)
            assert len({sum(p)%2 for p in side}) == 1
            neighbors = {q for p in side for q in adjacent(p) if inside(q)}
            assert len(neighbors - shape) < len(side)
            for j in range(6):
                i = j//2
                if any(p[i] == (lo,hi)[j%2][i] for p in side):
                    new = list(padding)
                    new[j] += 2
                    visit(tuple(new))
            return

        # Independently check the supplied perfect matching and the cut.
        cells = set(product(*(range(l,h+1) for l,h in zip(lo,hi)))) - shape
        for u,v in data:
            assert v in adjacent(u)
            cells.remove(u)
            cells.remove(v)
        assert not cells
        if cut == 'whole':
            assert connected_case(dims), (cycles,dims,padding)
        else:
            i,z = cut
            assert 0 <= i < 3 and lo[i] <= z < hi[i]
            for c in cycles:
                assert len({p[i] <= z for p in c}) == 1
            assert all((u[i] <= z) == (v[i] <= z) for u,v in data)
        tiled.append(padding)

    for base in product((0,1),repeat=6):
        visit(base)


def translate(a, delta):
    x,y,z = delta
    return frozenset((u+x,v+y,w+z) for u,v,w in a)


def pair_key(a,b):
    # Common translation, keeping the two vertex sets distinct.
    offset = tuple(-x for x in map(min,zip(*(a|b))))
    return frozenset((translate(a,offset), translate(b,offset)))


def pairs():
    firsts = list(shapes(8))
    seconds = {normalize(list(q)) for g in firsts for q in images(g)}
    seen = set()
    for a in firsts:
        for b in seconds:
            # At most two empty planes between their projected intervals.
            ranges = [range(-max(q[i] for q in b)-3, max(p[i] for p in a)+4)
                      for i in range(3)]
            for offset in product(*ranges):
                other = translate(b,offset)
                if not a.isdisjoint(other):
                    continue
                key = pair_key(a,other)
                if key in seen:
                    continue
                seen.update(pair_key(x,y) for x,y in zip(images(a), images(other)))
                yield tuple(key)


if __name__ == '__main__':
    from multiprocessing import Pool
    with Pool(6) as pool:
        for k in (8,10,12,14,16):
            n = sum(1 for _ in pool.imap_unordered(check, ((c,) for c in shapes(k)), 12))
            assert n
            print(f"{k} edges, {n} symmetry classes verified", flush=True)
        n = sum(1 for _ in pool.imap_unordered(check, pairs(), 12))
        assert n
        print(f"8+8 edges, {n} nearby pairs verified", flush=True)
