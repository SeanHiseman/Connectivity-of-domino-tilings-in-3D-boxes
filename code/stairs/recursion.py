# Recursion M_l -> M_(l-1):  r_l(K) = min over K' in K of |K - K'| + r*_(l-1)(up K').  K is tight if K' = K attains the minimum.
# For random flats F without coloops of M_l: K_0 = F, K_(i+1) = layer(l-i-1) minus up(K_i).  Checks, for every i:
#   tight      r(K_i) = r*(up K_i)
#   le1        every coloop c of K_1 has at most one up-neighbor outside up(K_1 without its coloops)     (hand proof, step 1)
#   recF       F_1 = closure(K_1) is tight                                                                (hand proof, step 1)
# and counts how often K_i has coloops (C) and how often it is not closed (W).      usage: python recursion.py l seconds seed
import sys, random, time
from collections import Counter
from octant import layer, up, down, draw
class Mat:
    """matroid M_l with incremental matching"""
    def __init__(s, l):
        s.l = l; s.L = layer(l); s.nb = {x: up(x)+(down(x) if k < l else []) for k in range(l, -1, -2) for x in layer(k)}; s.mate = {}; s.inv = {}
        for k in range(l-2, -1, -2):
            for x in layer(k): assert s.add(x) is True
        s.base = (dict(s.mate), dict(s.inv)); s.full = s.rank(s.L)
    def reset(s): s.mate, s.inv = dict(s.base[0]), dict(s.base[1])
    def add(s, x, do=True):
        prev = {}; todo = [x]
        for y in todo:
            for w in s.nb[y]:
                if w not in prev:
                    prev[w] = y
                    if w not in s.mate:
                        if do:
                            while w: y = prev[w]; nxt = s.inv.get(y); s.mate[w] = y; s.inv[y] = w; w = nxt
                        return True
                    todo.append(s.mate[w])
        return frozenset(y for y in todo if sum(y) == s.l)
    def rank(s, S): s.reset(); return sum(s.add(x) is True for x in sorted(S))
    def parts(s, S):
        """rank, coloops of S, closure of S"""
        s.reset(); cyc = set(); I = set(); r = 0
        for x in sorted(S):
            c = s.add(x)
            if c is True: r += 1; I.add(x)
            else: cyc |= c
        return r, I-cyc, set(S) | {x for x in s.L if x not in S and s.add(x, False) is not True}
mats = {}
def M(l):
    if l not in mats: mats[l] = Mat(l)
    return mats[l]
def ups(S): return {w for x in S for w in up(x)}
def dual(l, S): m = M(l); return len(S)-m.full+m.rank(set(m.L)-set(S))
def random_flat(l, rnd):
    """closure of a union of one or two circuits"""
    m = M(l); L = m.L; w = [rnd.choice((0, 0, 1, 2, 3, -1, -2)) for _ in range(3)]; nz = rnd.choice((.01, .5, 2, 6, 50)); key = {u: sum(x*y for x, y in zip(w, u))+rnd.random()*nz for u in L}
    if rnd.random() < .7:
        box = lambda: (lambda v, a: {u for u in L if all(p <= q <= r for p, q, r in zip(v, u, a))})([rnd.choice((0, 0, 0, 1, 2, 3, 4, 5)) for _ in range(3)], [rnd.choice((l, l, l, 0, 1, 2, 3, 4, 5, 6)) for _ in range(3)])
        S = set().union(*(box() for _ in range(rnd.choice((1, 1, 2, 3)))))
        if rnd.random() < .3: S = set(L)-S
        for u in S: key[u] -= 1000
    m.reset(); cs = [c for c in (m.add(x) for x in sorted(L, key=key.get)) if c is not True]; S = set().union(*rnd.sample(cs, min(len(cs), rnd.choice((1, 1, 2, 3)))))
    return frozenset(m.parts(S)[2])
if __name__ == '__main__':
    l, sec, seed = int(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3]); rnd = random.Random(seed); t0 = time.time(); st = Counter(); seen = set(); shown = Counter()
    while time.time()-t0 < sec:
        F = random_flat(l, rnd); st['draws'] += 1
        if F in seen: continue
        seen.add(F); st['flats'] += 1; K = set(F); pic = []
        for i in range(l):
            j = l-i; r, C, cl = M(j).parts(K); W = cl-K; pic.append((j, set(K), C, W))
            if not K: break
            if i: st['C>0 at K_%d' % i] += bool(C); st['W>0 at K_%d' % i] += bool(W)
            else: assert not C and not W
            if r != dual(j-1, ups(K)): st['NOT TIGHT K_%d' % i] += 1
            if i == 1:
                U = ups(K-C)
                if any(len(set(up(c))-U) > 1 for c in C): st['le1 FAILS'] += 1
                if M(j).rank(cl) != dual(j-1, ups(cl)): st['recF FAILS'] += 1
            K = set(layer(j-1))-ups(K)
        if any(C and W for _, _, C, W in pic[1:]) and shown['cw'] < 3:
            shown['cw'] += 1; print('l', l, 'levels: O = K_i, c = coloop of K_i, w = in the closure of K_i, not in K_i')
            rows = [[''.join('%s ' % ('c' if u in C else 'O' if u in K else 'w' if u in W else '.') for u in [(j-a, b, a-b) for b in range(a+1)]).rstrip().center(2*j+1) for a in range(j+1)] for j, K, C, W in pic[:4]]
            for a in range(l+1): print('   '.join(R[a] if a < len(R) else ' '*len(R[0]) for R in rows))
    print('l', l, dict(sorted(st.items())), flush=True)
