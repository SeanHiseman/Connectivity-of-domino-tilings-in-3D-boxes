# Chain version.  For a closed set F without coloops let (X, Omega) be what alternating paths reach from F (the smallest optimal white set), nullity(F) = |X|-|Omega|.
#   supported : every white cell of Omega has a cell of X below it.  Then A_n = X in layer l-2n is a chain, down(A_(n+1)) in up(A_n), with sum |A_n|-|up A_n| = nullity(F).
#   step      : nullity_l(F) = |F| - |up F| + nullity_(l-2)(A_1), A_1 = coloop-free part of layer l-2 minus up(closure of layer l-1 minus up F)   (hand proof)
#   full/stop : the greedy chain A_(n+1) = {y : down(y) in up(A_n)}, summed to the end / to the best stopping point        usage: python chain.py l seconds seed
import sys, random, time
from collections import Counter
from recursion import *
def greedy(F, l):
    A = set(F); t = best = 0
    while A:
        O = ups(A); t += len(A)-len(O); best = max(best, t); l -= 2
        if l < 0: break
        A = {y for y in layer(l) if all(z in O for z in down(y))}
    return t, best
def reach(l, F):
    m = M(l); m.reset(); un = [x for x in sorted(F) if m.add(x) is not True]; X = set(un); todo = list(un); Om = set()
    for y in todo:
        for w in m.nb[y]:
            if w not in Om:
                Om.add(w); z = m.mate[w]
                if z not in X: X.add(z); todo.append(z)
    return X, Om
def holes_flat(l, rnd):
    m = M(l); S = set(m.L)
    for _ in range(rnd.choice((1, 2, 2, 3, 3, 4, 5))):
        c = rnd.choice(m.L); k = rnd.randint(1, l-2); b = [max(0, x-rnd.randint(0, k)) for x in c]; a = [rnd.choice((l, l, l, x+rnd.randint(0, 3))) for x in c]
        S -= {u for u in m.L if all(p <= q <= s for p, q, s in zip(b, u, a))}
    return S
if __name__ == '__main__':
    l, budget, seed = int(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3]); rnd = random.Random(seed); t0 = time.time(); m = M(l); seen = set(); st = Counter({k: 0 for k in ('step FAILS', 'not supported', 'full differs', 'stop differs', 'A_1 not closed')})
    while time.time()-t0 < budget:
        if rnd.random() < .5: S = holes_flat(l, rnd)
        else:       # union of 1 to 4 bands or boxes
            S = set()
            for _ in range(rnd.choice((1, 2, 2, 3, 4))):
                a = [l]*3; a[rnd.randrange(3)] = rnd.choice((0, 0, 1, 1, 2, 3)); a[rnd.randrange(3)] = rnd.choice((l, l, l-1, l-2, l-3, l-4)); S |= {u for u in m.L if all(p <= q for p, q in zip(u, a))}
        if not S: continue
        _, _, cl = m.parts(S); r, C, _ = m.parts(cl); F = frozenset(cl-C)
        if not F or F in seen: continue
        seen.add(F); st['flats'] += 1; nu = len(F)-(r-len(C)); X, Om = reach(l, F); assert len(X)-len(Om) == nu and {x for x in X if sum(x) == l} == F
        if any(not any(z in X for z in down(w)) for w in Om):
            st['not supported'] += 1
            if st['not supported'] == 1: print('l', l, 'NOT SUPPORTED'); print('\n'.join(draw(F, l)), flush=True)
        g, best = greedy(F, l); st['full differs'] += g != nu; st['stop differs'] += best != nu
        if best != nu and st['stop differs'] == 1: print('l', l, 'best stop', best, 'nullity', nu); print('\n'.join(draw(F, l)), flush=True)
        E = ups(F); F1 = M(l-1).parts(set(layer(l-1))-E)[2]; K2 = set(layer(l-2))-ups(F1); r2, C2, _ = M(l-2).parts(K2); A1 = K2-C2; r1, _, cl1 = M(l-2).parts(A1)
        st['step FAILS'] += nu != len(F)-len(E)+len(A1)-r1 or not ups(F1) <= set(layer(l-2)) or any(z not in E for y in A1 for z in down(y)); st['A_1 not closed'] += cl1 != A1
    print('l', l, dict(st), flush=True)
