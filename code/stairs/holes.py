# delta(F) = nullity(F)?   on flats built from several holes: S = layer minus 1..5 random triangles {u >= b} (or boxes), F = coloop-free part of closure(S).
# delta(F) = sum |A_n| - |up(A_n)|, A_0 = F, A_(n+1) = {y in layer l-2n-2 : y+e_1, y+e_2, y+e_3 in up(A_n)}      usage: python holes.py l seconds seed
import sys, random, time
from collections import Counter
from recursion import *
def delta(F, l):
    A = set(F); t = 0
    while A:
        O = ups(A); t += len(A)-len(O); l -= 2
        if l < 0: break
        A = {y for y in layer(l) if all(z in O for z in down(y))}
    return t
if __name__ == '__main__':
    l, budget, seed = int(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3]); rnd = random.Random(seed); t0 = time.time(); m = M(l); seen = set(); st = Counter()
    while time.time()-t0 < budget:
        S = set(m.L)
        for _ in range(rnd.choice((1, 2, 2, 3, 3, 4, 5))):
            c = rnd.choice(m.L); k = rnd.randint(1, l-2); b = [max(0, x-rnd.randint(0, k)) for x in c]; a = [rnd.choice((l, l, l, x+rnd.randint(0, 3))) for x in c]
            S -= {u for u in m.L if all(p <= q <= s for p, q, s in zip(b, u, a))}
        st['draws'] += 1
        if not S: continue
        _, _, cl = m.parts(S); r, C, _ = m.parts(cl); F = frozenset(cl-C)
        if not F or F in seen or len(F) == len(m.L): continue
        seen.add(F); st['flats'] += 1; nu = len(F)-(r-len(C))
        if delta(F, l) != nu:
            st['DIFFERENT'] += 1
            if st['DIFFERENT'] < 3: print('l', l, 'nullity', nu, 'delta', delta(F, l)); print('\n'.join(draw(F, l)), flush=True)
    print('l', l, dict(st), flush=True)
