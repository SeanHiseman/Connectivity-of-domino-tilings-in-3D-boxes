"""Test the three-floor funnel by enumerating candidates for a component minimum.
Run python three_min.py a b. No SAT. See notes/FUNNEL.md.
"""
from collections import Counter
from functools import cache
import sys
import landscape as ls


def prepare(a,b):
    n,pos,idx,squares,hexes = ls.setup(a,b,3)
    # Branch in (y,x,z) order. The new edge has the largest bit so far.
    order = sorted(range(n),key=lambda i:(pos[i][1],pos[i][0],pos[i][2]))
    rank = {i:k for k,i in enumerate(order)}
    edges = {}
    options = [[] for i in order]
    for i in order:
        x,y,z = pos[i]
        for u,v,w in ((x,y,z+1),(x+1,y,z),(x,y+1,z)):
            if u<a and v<b and w<3:
                j = idx(u,v,w)
                bit = 1<<len(edges)
                edges[i,j] = bit
                options[rank[i]].append((1<<rank[j],bit))

    # Each signed determinant uses two edges sharing a projected site.
    positive = Counter()
    negative = Counter()
    for x in range(a):
        for y in range(b):
            earlier = []
            for z in range(3):
                i = idx(x,y,z)
                for dx,dy in ((1,0),(-1,0),(0,1),(0,-1)):
                    if 0<=x+dx<a and 0<=y+dy<b:
                        j = idx(x+dx,y+dy,z)
                        e = edges[min(i,j),max(i,j)]
                        for h,r,s,f in earlier:
                            d = (-1)**(z+h)*(dx*s-dy*r)
                            if z>h and d:
                                (positive if d>0 else negative)[max(e,f)] |= min(e,f)
                        earlier.append((z,dx,dy,e))

    # Maximize verticals, minimize lower verticals, then minimize x dominoes.
    # Also exclude down-trits before or after one flip.
    banned = set()
    down = set()
    adjacent = {e:[] for e in edges.values()}
    for i,j,k,l in squares:
        for u,v,r,s in ((i,j,l,k),(i,l,j,k)):
            source = edges[u,v] | edges[r,s]
            for e in (edges[u,r],edges[v,s]):
                adjacent[e].append(source)
        if pos[i][2] != pos[k][2]:
            banned.add(edges[i,j] | edges[l,k])
            if pos[i][2] == 0:
                # Shift this pair of verticals to the upper gap in two flips.
                banned.add(edges[i,l] | edges[j,k] | edges[l+a*b,k+a*b])
        else:
            X = edges[i,j] | edges[l,k]
            Y = edges[i,l] | edges[j,k]
            banned.add(X)
            for h in (-a*b,a*b):
                if 0 <= i+h < n:
                    for p,q in ((i,j),(l,k)):
                        banned.add(Y | edges[p+h,q+h])
    for cycle in hexes:
        bits = [edges[min(i,j),max(i,j)] for i,j in zip(cycle,cycle[1:]+cycle[:1])]
        for k in (0,1):
            # The two horizontal edges meet at a bend. Positive determinant
            # of lower and upper partner directions gives a down-trit.
            directions = {}
            for l in range(k,6,2):
                i,j = cycle[l],cycle[(l+1)%6]
                x,y,z = pos[i]
                u,v,w = pos[j]
                if z == w:
                    directions[z] = {(x,y):(u-x,v-y),(u,v):(x-u,y-v)}
            low,high = map(directions.get,sorted(directions))
            p, = low.keys() & high.keys()
            r,s = low[p]
            u,v = high[p]
            if r*v-s*u > 0:
                down.add(sum(bits[k::2]))
                for e in bits[k::2]:
                    for pair in adjacent[e]:
                        down.add((sum(bits[k::2])^e) | pair)
    check = {e:[] for e in edges.values()}
    for mask in sorted(banned | down,key=int.bit_count):
        e = 1 << (mask.bit_length()-1)
        check[e].append(mask^e)

    return edges,options,positive,negative,check,down


def run(a,b):
    edges,options,positive,negative,check,down = prepare(a,b)
    n = a*b*3
    # Keep past bits only if some future edge can still use them.
    live = [0]*(n+1)
    for i in reversed(range(n)):
        live[i] = live[i+1]
        for bit,e in options[i]:
            live[i] |= positive[e] | negative[e]
            for mask in check[e]:
                live[i] |= mask

    def visit(free,t,prefix=None,score=0):
        if not free:
            if prefix is not None:
                test_exit(prefix,score)
            return 1,0
        count,best = 0,-4*n
        first = free & -free
        for bit,e in options[first.bit_length()-1]:
            if free & bit:
                for mask in check[e]:
                    if t & mask == mask:
                        break
                else:
                    rest = free^first^bit
                    k = (rest & -rest).bit_length()-1 if rest else n
                    # Cache only at the start of a site to keep memory down.
                    solve = cached if k%3 == 0 else visit
                    state = (t|e)&live[k]
                    num,w = solve(rest,state)
                    count += num
                    delta = (positive[e]&t).bit_count()-(negative[e]&t).bit_count()
                    w += delta
                    if num and w>best:
                        best = w
                    if prefix is not None and num and score+w>0:
                        visit(rest,state,prefix|e,score+delta)
        return count,best

    cached = cache(visit)
    count,best = visit((1<<n)-1,0)
    assert best%4 == 0
    print(a,b,count,best//4,flush=True)
    if best>0:
        # Enumerate just the positive leaves using exact suffix maxima.
        # One initial flip followed by a pattern in down gives an exit.
        _,pos,_,squares,hexes = ls.setup(a,b,3)
        flips = []
        for i,j,k,l in squares:
            x,y = edges[i,j]|edges[l,k],edges[i,l]|edges[j,k]
            for src,dst in ((x,y),(y,x)):
                flips.append((src,src|dst,[m for m in down if m&dst]))
        found = Counter()

        def partners(mask):
            t = [0]*n
            for (i,j),e in edges.items():
                if mask&e:
                    t[i],t[j] = j,i
            return tuple(t) if n>256 else bytes(t)

        def test_exit(t,w):
            assert w>0 and w%4==0
            found[w//4] += 1
            for src,change,targets in flips:
                if t&src == src:
                    u = t^change
                    if not any(u&m == m for m in targets):
                        continue
                    for pair,swap,patterns in flips:
                        if u&pair != pair:
                            continue
                        v = u^swap
                        if any(m.bit_count()==3 and v&m==m for m in patterns):
                            # Replay with actual partner arrays and the shade formula.
                            x,y,z = map(partners,(t,u,v))
                            assert ls.twist4(x,pos)==w and ('f',y) in ls.moves(x,squares,[])
                            assert ('f',z) in ls.moves(y,squares,[])
                            assert any(ls.twist4(q,pos)==w-4 for _,q in ls.moves(z,[],hexes))
                            return
            print('unresolved',[(i,j) for (i,j),e in edges.items() if t&e],flush=True)
            raise AssertionError('two setup flips insufficient')

        visit((1<<n)-1,0,0)
        assert found
        print('positive candidates with exits after two flips',found,flush=True)
    cached.cache_clear()
    return count,best//4


if __name__ == '__main__':
    run(*map(int,sys.argv[1:]))
