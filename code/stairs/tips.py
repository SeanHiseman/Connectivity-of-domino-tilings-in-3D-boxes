# F closed without coloops in M_l (layer l).  For a cell c of layer l+1 let N(c) = up(c) & F.  Can two cells c != c' have N(c) = N(c') = {y}?  ("double tip", the smallest trapped set)
# Greedy for larger ones: Q in F with r(F - Q) = r(F) (so Q can be free of holes) and more than |Q| cells c with 0 != N(c) <= Q ("trap").     usage: python tips.py l seconds seed
import sys, random, time
from collections import Counter
from recursion import *
from chain import holes_flat
def flats(l, rnd, budget):
    m = M(l); seen = set(); t0 = time.time()
    while time.time()-t0 < budget:
        if rnd.random() < .5: S = holes_flat(l, rnd)
        else:
            S = set()
            for _ in range(rnd.choice((1, 2, 2, 3, 4))):
                a = [l]*3; a[rnd.randrange(3)] = rnd.choice((0, 0, 1, 1, 2, 3)); a[rnd.randrange(3)] = rnd.choice((l, l, l-1, l-2, l-3, l-4)); S |= {u for u in m.L if all(p <= q for p, q in zip(u, a))}
        if not S: continue
        _, _, cl = m.parts(S); r, C, _ = m.parts(cl); F = frozenset(cl-C)
        if F and F not in seen: seen.add(F); yield F, r-len(C)
if __name__ == '__main__':
    l, budget, seed = int(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3]); rnd = random.Random(seed); m = M(l); st = Counter(flats=0, double_tip=0, trap=0); shown = Counter()
    for F, r in flats(l, rnd, budget):
        st['flats'] += 1; N = {c: frozenset(up(c)) & F for c in layer(l+1)}; one = Counter(next(iter(v)) for v in N.values() if len(v) == 1)
        if max(one.values(), default=0) > 1:
            st['double_tip'] += 1
            if not shown['d']: shown['d'] = 1; print('l', l, 'DOUBLE TIP at', [y for y in one if one[y] > 1]); print('\n'.join(draw(F, l)), flush=True)
        best = None          # grow Q from each start, always adding the vertex set of a cell that costs least
        for y in F:
            Q = {y}
            while True:
                cnt = sum(1 for v in N.values() if v and v <= Q)
                if m.rank(F-Q) < r: break
                if cnt > len(Q): best = set(Q); break
                new = [(len(v-Q), rnd.random(), v) for v in N.values() if v & Q and not v <= Q]
                if not new or len(Q) > 12: break
                Q |= min(new)[2]
            if best: break
        if best:
            st['trap'] += 1
            if not shown['t']:
                shown['t'] = 1; print('l', l, 'TRAP, Q =', sorted(best), 'cells', sum(1 for v in N.values() if v and v <= best))
                print('\n'.join(' '*(l-a)+' '.join('Q' if u in best else 'O' if u in F else '.' for u in [(l-a, b, a-b) for b in range(a+1)]) for a in range(l+1)), flush=True)
    print('l', l, dict(st), flush=True)
