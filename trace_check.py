"""Finite sanity checks for the one-axis normal form against explicit flip graphs."""
from barrier import tile, xyz
from verify_lemma import adjacent, tilings


def footprints(t, axis):
    events = []
    for a, b in map(tuple, t):
        if a[axis] == b[axis]:
            e = frozenset(v[:axis] + v[axis+1:] for v in (a,b))
            events.append((a[axis], e))
    return frozenset(events)


def normal(events, n):
    # The stacks store occurrences rather than just edge labels.
    stacks = {}
    live = {}
    for k, (_, e) in enumerate(sorted(events, key=lambda t: t[0])):
        u, v = [stacks.setdefault(x, []) for x in e]
        if u and v and u[-1] == v[-1]:
            del live[u.pop()]
            v.pop()
        else:
            live[k] = e
            u.append(k)
            v.append(k)

    def depths(order):
        last = {}
        result = {}
        for i in order:
            e = live[i]
            d = 1 + max(last.get(x, 0) for x in e)
            for x in e:
                last[x] = d
            result[i] = d
        return result

    down, up = depths(live), depths(reversed(live))
    key = frozenset((down[i]-1, e) for i, e in live.items())
    forced = frozenset((down[i]-1, e) for i, e in live.items()
                       if down[i] + up[i] == n+1)
    return key, forced


def partial(free):
    if not free:
        yield frozenset()
        return
    a = min(free)
    yield from partial(free-{a})
    for b in free:
        if adjacent(a,b):
            for m in partial(free-{a,b}):
                yield m | {frozenset([a,b])}


def components(dims):
    w, l, n = dims
    cells = [(x,y,z) for z in range(n) for y in range(l) for x in range(w)]
    # Build the actual flip graph from the two possible sides of each square.
    moves = []
    for x,y,z in cells:
        if z+1 == n:
            continue
        for a,b in ((x+1,y), (x,y+1)):
            if a == w or b == l:
                continue
            u,v,r,s = (x,y,z), (a,b,z), (x,y,z+1), (a,b,z+1)
            left = frozenset([frozenset([u,v]),frozenset([r,s])])
            right = frozenset([frozenset([u,r]),frozenset([v,s])])
            moves.extend([(left,right),(right,left)])
    remaining = set(tilings(cells))
    count = len(remaining)
    keys = set()
    while remaining:
        comp = [remaining.pop()]
        for t in comp:
            for a,b in moves:
                if a <= t:
                    u = (t-a) | b
                    if u in remaining:
                        remaining.remove(u)
                        comp.append(u)
        values = [footprints(t,2) for t in comp]
        key, forced = normal(values[0], n)
        assert key in values and key not in keys
        keys.add(key)
        assert all(normal(e,n) == (key,forced) for e in values)
        assert forced == frozenset.intersection(*values)
        assert (not forced) == any(all(z < n-2 for z,_ in e) for e in values)
        for end in (0,n-1):
            face = frozenset(e for z,e in forced if z==end)
            free = {(x,y) for x,y,_ in cells} - set().union(*face)
            actual = {frozenset(e for z,e in events if z==end) for events in values}
            assert actual == {face | m for m in partial(free)}
    print(dims, count, 'tilings in', len(keys), 'classes')


def sweep(example, axis, n):
    # Direct physical moves. Move all horizontal edges toward level zero.
    # Use an extra set for the verticals to check every flip geometrically.
    rows = [set() for _ in range(n)]
    vert = [set() for _ in range(n)]
    for a,b in map(tuple,example):
        edge = frozenset(v[:axis]+v[axis+1:] for v in (a,b))
        k = min(a[axis],b[axis])
        if len(edge)==1:
            vert[k].update(edge)
        else:
            rows[k].add(edge)
    while True:
        for k in range(1,n):
            common = rows[k] & rows[k-1]
            if common:
                e = min(common, key=sorted)
                rows[k].remove(e)
                rows[k-1].remove(e)
                vert[k-1].update(e)
                break
        else:
            shift = next(((k,e) for k in range(2,n) for e in rows[k]
                          if e <= vert[k-2]),None)
            if shift is None:
                return frozenset((k,e) for k in range(n) for e in rows[k])
            k,e = shift
            vert[k-2].difference_update(e)
            rows[k-2].add(e)
            rows[k].remove(e)
            vert[k-1].update(e)


def deficiency(sites):
    # Expand along alternating paths until no black root can augment.
    mates = {}
    def add(a,seen):
        for b in sites:
            if b not in seen and adjacent(a,b):
                seen.add(b)
                if b not in mates or add(mates[b],seen):
                    mates[b]=a
                    return True
        return False
    for a in sites:
        if sum(a)%2:
            add(a,set())
    return len(sites)-2*len(mates)


if __name__ == '__main__':
    for dims in [(2,2,4), (2,3,4), (3,3,2), (3,2,5)]:
        components(dims)
    example = {frozenset([xyz(i),xyz(j)]) for i,j in enumerate(tile)}
    for axis, n in enumerate((12,14,3)):
        key,forced = normal(footprints(example,axis), n)
        assert key==sweep(example,axis,n)
        def reverse(v):
            return v[:axis]+(n-1-v[axis],)+v[axis+1:]
        reflected = {frozenset(map(reverse,e)) for e in example}
        opposite = sweep(reflected,axis,n)
        # Match repeated copies of the same edge in their physical order.
        rigid = set()
        for edge in {e for _,e in key}:
            early = sorted(k for k,e in key if e==edge)
            late = sorted(n-1-k for k,e in opposite if e==edge)
            assert len(early)==len(late)
            rigid.update((a,edge) for a,b in zip(early,late) if a==b)
        assert rigid==forced
        base={v[:axis]+v[axis+1:] for edge in example for v in edge}
        for end in (0,n-1):
            free=base-{v for k,e in forced if k==end for v in e}
            if axis==2:
                remaining={x+12*y for x,y in free}
                if end==0:
                    for i in [35,46,50,52,57,59,63,70,74,83,100,107,115,126,134,137]:
                        remaining.remove(i)
                        remaining.remove(i+12)
                    while remaining:
                        i=min(remaining)
                        assert i%12!=11
                        remaining.remove(i)
                        remaining.remove(i+1)
                else:
                    assert remaining=={i for i in range(168)
                                       if tile[168+i]==336+i or
                                       (tile[168+i]//168==1 and tile[336+i]==tile[168+i]+168)}
            assert deficiency(free)==(2 if axis==1 else 0)
            print('axis',axis,'end',end,'free',len(free),'deficiency',deficiency(free))
