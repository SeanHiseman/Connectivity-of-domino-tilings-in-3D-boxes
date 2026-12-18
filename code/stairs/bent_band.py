# Independent check (own matching code, nothing imported).  Layer 11, F = {u_1 <= 1 or u_2 <= 1} and u_3 <= 8.
# Claims: F is a circuit of M_11, F is closed, F is not a convex set {v <= u <= a}; which conditions detect the sets H that contain F?
import sys
sys.setrecursionlimit(100000)
def layer(l): return [(a, b, l-a-b) for a in range(l+1) for b in range(l+1-a)]
def add(x, e): return tuple(p+q for p, q in zip(x, e))
E = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]; N = [(-a, -b, -c) for a, b, c in E]
def tileable_into(l, S):
    """can S (in layer l) and all blacks of layers l-2, l-4, ... be matched into the whites of layers < l ?"""
    mate = {}
    def go(x, seen):
        for e in N+E:
            w = add(x, e)
            if min(w) < 0 or sum(w) >= l or w in seen: continue
            seen.add(w)
            if w not in mate or go(mate[w], seen): mate[w] = x; return True
        return False
    return all(go(x, set()) for k in range(l-2, -1, -2) for x in layer(k)) and all(go(x, set()) for x in S)
def check(l, F, name):
    F = sorted(F); whole = tileable_into(l, F); minus = [tileable_into(l, [x for x in F if x != y]) for y in F]; out = [u for u in layer(l) if u not in F]
    lo = [min(u[m] for u in F) for m in range(3)]; hi = [max(u[m] for u in F) for m in range(3)]; convex = sum(all(p <= q <= r for p, q, r in zip(lo, u, hi)) for u in layer(l)) == len(F)
    closed = all(tileable_into(l, [x for x in F if x != F[0]]+[u]) for u in out)
    print(name, 'layer', l, ' cells', len(F), ' rank of the layer', (l+1)**2//4, ' F independent', whole, ' F minus any one cell independent', all(minus), ' closed', closed, ' convex', convex, flush=True)
if __name__ == '__main__':
    check(9, {u for u in layer(9) if min(u) == 0}-{(9, 0, 0), (0, 9, 0)}, 'three rows minus two corners')
    for l in range(8, 15):
        for h in (1, 2):
            for c in range(l-5, l):
                F = {u for u in layer(l) if (u[0] <= h or u[1] <= h) and u[2] <= c}
                if tileable_into(l, F): continue
                if all(tileable_into(l, F-{y}) for y in F): check(l, F, 'bent band h=%d, u_3 <= %d' % (h, c))
