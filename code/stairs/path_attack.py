# Path case of (X) where closed sets matter (t = 7 to 12).  States are built so that one to three closed sets hold as many holes as possible (holes = unused cells H of layer t-1, a basis).
# From a state M1 follow every alternating path hole ln, cn, l(n-1), ..., c1, l0 with H - ln + l_i a basis only for i = 0; M2 = M1 switched along it.  Skip pairs settled by the
# chord and split lemmas; look for a way from M1 to M2 by single changes and hexagon turns, searching from both ends.   usage: python path_attack.py t seconds seed [cap]
import sys, random, time, json
from collections import Counter
from octant import layer, up, down, draw
from recursion import M as Mt
minus = lambda u, m: tuple(v-(n == m) for n, v in enumerate(u))
class Holes:
    """circuits C(d;H) of the covered cells d for a basis H"""
    def __init__(s, t): s.m = Mt(t-1); s.known = {}
    def circ(s, H):
        if H not in s.known:
            if len(s.known) > 4000: s.known.clear()
            s.m.reset()
            s.known[H] = {d: s.m.add(d, False) for d in s.m.L if d not in H} if all(s.m.add(x) is True for x in sorted(H)) else None
        return s.known[H]
def moves(X, M, H):
    """single changes and hexagon turns: M is a frozenset of (cell, partner)"""
    ci = X.circ(H); D = dict(M)
    for c, d in M:
        for g in up(c):
            if g in H and g in ci[d]: yield (M-{(c, d)}) | {(c, g)}, (H-{g}) | {d}
    for c in D:
        q = (c[0]+1, c[1], c[2])
        if q[1] and q[2]:
            tr = [minus(q, m) for m in range(3)]
            if all(x in D for x in tr):
                for a in (1, 2):
                    if all(D[tr[m]] == minus(tr[m], (m+a) % 3) for m in range(3)): yield (M-{(x, D[x]) for x in tr}) | {(tr[m], minus(tr[m], (m-a) % 3)) for m in range(3)}, H
def join(X, A, B, cap):
    """List of matchings, [] for disconnection, None for a cap hit."""
    side = [{A[0]: None}, {B[0]: None}]; front = [[A], [B]]
    def trace(k, M):
        result = []
        while M is not None:
            result.append(M)
            M = side[k][M]
        return result
    while front[0] and front[1]:
        k = len(front[0]) > len(front[1]); new = []
        for M, H in front[k]:
            for N, G in moves(X, M, H):
                if N not in side[k]:
                    side[k][N] = M; new.append((N, G))
                    if N in side[1-k]: return trace(0, N)[::-1]+trace(1, N)[1:]
            if len(side[0])+len(side[1]) > cap: return None
        front[k] = new
    return []
def record(file, t, A, B, route, **meta):
    data = dict(t=t, A=sorted(A), B=sorted(B), **meta)
    if route:
        data['steps'] = [sorted(y-x) for x, y in zip(route, route[1:])]
        data['extra'] = len({c for step in data['steps'] for c,d in step} - {c for c,d in A-B})
    else:
        data['status'] = 'cap' if route is None else 'disconnected'
    with open(file, 'a') as out: print(json.dumps(data, separators=(',', ':')), file=out)
    return data
def build(X, t, rnd):
    m = X.m; l = t-1; order = {u: rnd.random()*rnd.choice((.1, 1, 3)) for u in m.L}
    for k in range(rnd.choice((1, 1, 2, 2, 3))):
        a = [l]*3; b = [0]*3; a[rnd.randrange(3)] = rnd.choice((0, 1, 1, 2, 3)); a[rnd.randrange(3)] = rnd.choice((l, l, l-1, l-2, l-3)); b[rnd.randrange(3)] = rnd.choice((0, 0, 0, 1, 2)); S = {u for u in m.L if all(p <= q <= r for p, q, r in zip(b, u, a))}
        if S:
            for u in m.parts(S)[2]: order[u] -= rnd.choice((5, 10))
    m.reset(); H = frozenset(u for u in sorted(m.L, key=order.get) if m.add(u) is True); pre = [rnd.random()*rnd.choice((.2, 1)) for _ in range(3)]; inH = rnd.choice((-1, 0, 1, 3))      # inH > 0: avoid cells next to holes
    mate = {}; cost = {c: rnd.random()+inH*sum(x in H for x in up(c)) for c in layer(t)}
    def go(v, seen):
        for c in sorted(down(v), key=lambda c: cost[c]+pre[[i for i in range(3) if c[i] > v[i]][0]]):
            if c not in seen:
                seen.add(c)
                if c not in mate or go(mate[c], seen): mate[c] = v; return True
        return False
    for v in sorted(set(m.L)-H, key=lambda v: rnd.random()): assert go(v, set())
    return frozenset(mate.items()), H
def paths(X, M, H, nmax, limit):
    ci = X.circ(H); D = dict(M); by = {}
    for c, d in M:
        for x in up(c):
            if x != d: by.setdefault(x, []).append(c)
    out = []
    def go(g, l, cs):
        if len(out) >= limit: return
        for c in by.get(l[-1], ()):
            d = D[c]
            if c in cs or d in l: continue
            if g in ci[d]:
                if cs: out.append((l+[d], cs+[c]))
            elif len(cs) < nmax-1: go(g, l+[d], cs+[c])
    for g in sorted(H, key=lambda g: hash((g, len(M)))): go(g, [g], [])
    return out
if __name__ == '__main__':
    t, budget, seed = int(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3]); cap = int(sys.argv[4]) if len(sys.argv) > 4 else 3000; rnd = random.Random(seed); X = Holes(t); t0 = time.time(); st = Counter(); ways = Counter()
    while time.time()-t0 < budget:
        M1, H = build(X, t, rnd); st['states'] += 1; ci = X.circ(H); D = dict(M1); P = paths(X, M1, H, 7, 3000); rnd.shuffle(P); st['paths'] += len(P)
        for l, cs in P[:60]:
            l = l[::-1]; cs = cs[::-1]; n = len(cs); third = [next((x for x in up(c) if x not in (l[i], l[i+1])), None) for i, c in enumerate(cs)]
            if any(x in l and (i, l.index(x)) not in ((0, n), (n-1, 0)) for i, x in enumerate(third)): st['chord'] += 1; continue
            H2 = (H-{l[-1]}) | {l[0]}
            if any(x in H and X.circ((H-{x}) | {l[0]}) for x in third[1:-1]): st['split'] += 1; continue
            M2 = frozenset((M1-{(c, l[i]) for i, c in enumerate(cs)}) | {(c, l[i+1]) for i, c in enumerate(cs)}); r = join(X, (M1, H), (M2, H2), cap); st['searched'] += 1
            data = record(f'logs/path_pairs_{t}_{seed}.jsonl', t, M1, M2, r, cap=cap, state=st['states'])
            if r: ways[n, len(r)-1, data['extra']] += 1
            else:
                st['NOT JOINED' if r == [] else 'cap hit'] += 1
                print('state', st['states'], data['status'], 'saved', flush=True)
                if r == []:
                    print('t', t, 'NOT JOINED n', n, 'path', l, cs, '\nC', sorted(D), '\nholes', sorted(H)); a = draw(set(D), t); b = draw(H, t-1)+['']
                    print('\n'.join(a[r].ljust(2*t+6)+b[r] for r in range(t+1)), flush=True)
                    sys.exit(1)
            if time.time()-t0 > budget: break
    print('t', t, dict(st), '\n  (n, moves, extra cells)', dict(sorted(ways.items())), flush=True)
