# Claim (B).  Layer s: set O of whites.  Layer s+1: Full = blacks whose up-neighbors are all in O; X a subset of Full; G = Full - X.
# P = whites of layer s+2 with no up-neighbor in X.  C = cells of O with no down-neighbor in X.  Y = blacks of layer s-1 with all three down-neighbors in O.
# (B): if C is not empty and every nonempty R in C has |Y & up(R)| >= |R|+1, then G cannot be matched into P (g next to p).
# usage: python claim_b.py s exhaustive      or      python claim_b.py s seconds seed        (random sets with hill climbing)
import sys, random, time
from octant import layer, up, down, draw
s = int(sys.argv[1]); Ls, V, D2, U1 = layer(s), layer(s+1), layer(s+2), layer(s-1)
iV = {v: i for i, v in enumerate(V)}; iS = {v: i for i, v in enumerate(Ls)}
upV = [sum(1 << iS[w] for w in up(v)) for v in V]; dnS = [sum(1 << iV[v] for v in down(c)) for c in Ls]
upP = [sum(1 << iV[v] for v in up(p)) for p in D2]; dnY = [sum(1 << iS[c] for c in down(y)) for y in U1]
PatV = [[k for k, p in enumerate(D2) if upP[k] >> i & 1] for i in range(len(V))]; YatS = [[k for k in range(len(U1)) if dnY[k] >> i & 1] for i in range(len(Ls))]
def match(left, adj, ok):
    mate = {}
    def go(x, seen):
        for w in adj[x]:
            if ok[w] and w not in seen:
                seen.add(w)
                if w not in mate or go(mate[w], seen): mate[w] = x; return True
        return False
    miss = sum(not go(x, set()) for x in left); return miss, mate, go
def test(O, X):
    """(size of C, number of cells of C at which the strict condition fails, number of G that cannot be matched); (B) fails iff (>0, 0, 0)"""
    full = [i for i in range(len(V)) if upV[i] & ~O == 0]; X &= sum(1 << i for i in full); C = [i for i in range(len(Ls)) if O >> i & 1 and not dnS[i] & X]
    if not C: return 0, 0, 0
    okP = [not u & X for u in upP]; mg = match([i for i in full if not X >> i & 1], PatV, okP)[0]
    okY = [d & ~O == 0 for d in dnY]; miss, mate, go = match(C, YatS, okY); bad = miss
    if not miss:
        for c in C:
            m2 = dict(mate)
            def go2(x, seen):
                for w in YatS[x]:
                    if okY[w] and w not in seen:
                        seen.add(w)
                        if w not in m2 or go2(m2[w], seen): return True
                return False
            bad += not go2(c, set())
    return len(C), bad, mg
def show(O, X):
    print('O = layer s set            X (O), G (g), rest of layer s+1 (.)'); a = draw({Ls[i] for i in range(len(Ls)) if O >> i & 1}, s); full = {V[i] for i in range(len(V)) if upV[i] & ~O == 0}; xs = {V[i] for i in range(len(V)) if X >> i & 1} & full
    b = [' '*(s+1-a_)+' '.join('O' if v in xs else 'g' if v in full else '.' for v in [(s+1-a_, b_, a_-b_) for b_ in range(a_+1)]) for a_ in range(s+2)]
    for r in range(s+2): print((a[r] if r <= s else '').ljust(2*s+6), b[r])
if sys.argv[2] == 'exhaustive':
    n = strict = 0
    for O in range(1, 1 << len(Ls)):
        full = [i for i in range(len(V)) if upV[i] & ~O == 0]
        for m in range(1 << len(full)):
            X = sum(1 << full[k] for k in range(len(full)) if m >> k & 1); c, b, g = test(O, X); n += 1; strict += c > 0 and b == 0
            if c and not b and not g: print('COUNTEREXAMPLE'); show(O, X); sys.exit()
    print('s', s, 'pairs', n, 'with the strict condition', strict, 'no counterexample')
else:
    t0 = time.time(); rnd = random.Random(int(sys.argv[3])); best = (99, 99); n = runs = strict = 0
    while time.time()-t0 < float(sys.argv[2]):
        runs += 1; O = (1 << len(Ls))-1
        for i in range(len(Ls)):
            if rnd.random() < rnd.choice((0, .05, .15)): O &= ~(1 << i)
        X = sum(1 << i for i in range(len(V)) if rnd.random() < .5); T = 1.; cur = test(O, X); f = lambda t: t[1]+t[2] if t[0] else 9
        for step in range(1500):
            O2, X2 = O, X
            if rnd.random() < .35: O2 ^= 1 << rnd.randrange(len(Ls))
            else: X2 ^= 1 << rnd.randrange(len(V))
            new = test(O2, X2); n += 1; strict += new[0] > 0 and new[1] == 0
            if f(new) <= f(cur) or rnd.random() < 2.718**((f(cur)-f(new))/T): O, X, cur = O2, X2, new
            T = max(.15, T*.997)
            if cur[0] and f(cur) == 0: print('COUNTEREXAMPLE', cur); show(O, X); sys.exit()
            if cur[0] and f(cur) < sum(best): best = cur[1:]
    print('s', s, 'runs', runs, 'pairs', n, 'with the strict condition', strict, 'closest (strict failures, unmatched)', best, 'no counterexample')
