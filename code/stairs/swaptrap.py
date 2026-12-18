# Swap trap: F closed without coloops in M_l, B a set of nu(F) cells of F with F - B a basis of F (B = covered cells when F holds as many holes as it can),
# X = some corners l*e_m in F whose corner cell (l+1)*e_m is in C (it can only use that corner).  Cells c of layer l+1, not corner cells, with 0 != up(c)&F inside B.
# If these cells cannot all be matched into B - X, leave one out (c1) and look at all cells that can take its place.  Two of them with a neighbor outside F: a swap trap.
# usage: python swaptrap.py l seconds seed
import sys, random, time
from collections import Counter
from recursion import *
from tips import flats
def cobasis(m, F, rnd):
    w = [rnd.choice((0, 0, 1, 2, 3, -1, -2)) for _ in range(3)]; nz = rnd.choice((.01, .5, 2, 6)); c = rnd.choice(sorted(F))
    key = (lambda u: sum(x*y for x, y in zip(w, u))+rnd.random()*nz) if rnd.random() < .5 else (lambda u: -sum(abs(x-y) for x, y in zip(c, u))+rnd.random()*nz)
    m.reset(); return {u for u in sorted(F, key=key) if m.add(u) is not True}       # the last ones in the order are left over
if __name__ == '__main__':
    l, budget, seed = int(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3]); rnd = random.Random(seed); m = M(l); st = Counter({'flats': 0, 'choices': 0, 'SWAP TRAP': 0}); corner = [tuple(l*(i == k) for i in range(3)) for k in range(3)]; n = 0
    for F, r in flats(l, rnd, budget):
        if len(F) == len(m.L): continue
        st['flats'] += 1; cells = [(c, set(up(c))) for c in layer(l+1) if max(c) <= l]; cells = [(c, v & F, bool(v-F)) for c, v in cells if v & F]; best = None
        for _ in range(60):
            B = cobasis(m, F, rnd); assert len(B) == len(F)-r
            for X in {frozenset(), frozenset(x for x in corner if x in B), frozenset(x for x in corner if x in B and rnd.random() < .5)}:
                st['choices'] += 1; S = {c: v-X for c, v, _ in cells if v <= B}; ex = {c for c, v, e in cells if v <= B and e}; mate = {}
                def go(c, seen):
                    for y in S[c]:
                        if y not in seen:
                            seen.add(y)
                            if y not in mate or go(mate[y], seen): mate[y] = c; return True
                    return False
                un = [c for c in sorted(S, key=lambda c: rnd.random()) if not go(c, set())]
                for c1 in un:
                    R = {c1}; todo = [c1]
                    for c in todo:
                        for y in S[c]:
                            if mate[y] not in R: R.add(mate[y]); todo.append(mate[y])
                    if len(R & ex) > 1 and (best is None or len(R) < len(best[0])): best = (R, set().union(*(S[c] for c in R)), R & ex, X, B)
        if best:
            st['SWAP TRAP'] += 1; R, Q, e, X, B = best; n += 1
            if n <= 3:
                print('l', l, 'SWAP TRAP nullity', len(B), ' cells', sorted(R), ' exits', sorted(e), ' locked corners', sorted(X)); print('\n'.join(' '*(l-a)+' '.join('Q' if u in Q else 'X' if u in X else 'b' if u in B else 'O' if u in F else '.' for u in [(l-a, b, a-b) for b in range(a+1)]) for a in range(l+1)), flush=True)
    print('l', l, dict(st), flush=True)
