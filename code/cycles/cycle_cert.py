"""Supply local matching or Hall certificates for cycle_check.py."""
from itertools import product


def certificate(cycles, lo, hi, small):
    sites = frozenset.union(*cycles)
    # Encode the small grid for the alternating-path search only.
    def pack(x, y, z):
        return x + 64*y + 4096*z

    def unpack(u):
        z, r = divmod(u + 2080, 4096)
        y, x = divmod(r, 64)
        return x-32, y-32, z

    def match(left, right):
        cells = {pack(*p) for p in product(*(range(a,b+1) for a,b in zip(left,right)))}
        cells.difference_update(pack(*p) for p in sites)
        order = sorted(cells)
        step = next(d for a,b,d in zip(left,right,(1,64,4096)) if (b-a)%2)
        partners = {}
        for p in order:
            if p not in partners and p+step in cells and p+step not in partners:
                partners[p], partners[p+step] = p+step, p

        # Failure exposes a deficient set on the starting color.
        def augment(u):
            visited.add(u)
            for d in (1,-1,64,-64,4096,-4096):
                v = u+d
                if v not in cells:
                    continue
                if v not in partners or (partners[v] not in visited and augment(partners[v])):
                    partners[u], partners[v] = v, u
                    return True
            return False

        best = None
        for z in order:
            if z in partners:
                continue
            visited = set()
            if not augment(z):
                side = {unpack(t) for t in visited}
                cost = sum(bound[i] in {p[i] for p in side}
                           for i in range(3) for bound in (left, right))
                if best is None or cost < best[0]:
                    best = cost, side
                    if not cost:
                        break
        if best:
            return 'hall', best[1]
        return 'tile', [(unpack(u),unpack(v)) for u,v in partners.items() if u < v]

    kind, proof = match(lo, hi)
    if kind == 'hall':
        return 'hall', proof
    if small:
        return 'whole', proof
    # Try a cut between cycles, or detach an intact end floor.
    for i in range(3):
        planes = [range(min(p[i] for p in c), max(p[i] for p in c)) for c in cycles]
        for z in range(lo[i], hi[i]):
            if any(z in span for span in planes):
                continue
            left, right = list(lo), list(hi)
            left[i], right[i] = z+1, z
            if all((b-a)%2 == 0 for a,b in zip(lo,right)):
                continue
            flag, a = match(lo, right)
            if flag == 'tile':
                flag, b = match(left, hi)
                if flag == 'tile':
                    return (i,z), a+b
    return 'whole', proof
