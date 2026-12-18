# Directed search for a counterexample.  c is a lowest cell at distance (Di, Dj, Dk) from the far walls, ck >= Di+Dj-1, so the triangle
# X = {x : level s+1, x_i > c_i, x_j > c_j} can be sealed.  All other lowest cells are peeled, their partners are holes A' (avoiding X, c+e_i, c+e_j).
# We look for hole sets for which c -> c+e_i and c -> c+e_j are both possible, and test whether single moves join them.
# usage: python wall_case.py Di Dj Dk ci cj ck seconds seed
import sys, random, time
from collections import Counter
from stairs import E, add, box, match, has
from order import test, linked
Di, Dj, Dk, ci, cj, ck, sec, seed = map(int, sys.argv[1:9]); rnd = random.Random(seed); c = (ci, cj, ck); s = sum(c); B = box(ci+Di+1, cj+Dj+1, ck+Dk+1); st = Counter(); t0 = time.time()
U = {x for x in B if sum(x) > s}; X = {x for x in U if sum(x) == s+1 and x[0] > ci and x[1] > cj}; d, g = add(c, E[0]), add(c, E[1]); f = add(c, E[2])
F = [x for x in U if sum(x) == s+1 and x not in X and x not in (d, g)]; white = sum(1 for x in U if (sum(x)-s) % 2 == 0)+1; black = len(U)-white+1; need = black-white
low = [x for x in B if sum(x) == s and x != c]; seen = set()
print('D', (Di, Dj, Dk), 'c', c, 'box', (ci+Di+1, cj+Dj+1, ck+Dk+1), 'X', len(X), 'free blacks', len(F), 'holes needed', need, flush=True)
if 0 <= need <= len(F):
    while time.time()-t0 < sec:
        A = frozenset(rnd.sample(F, need))
        if A in seen:
            st['repeat'] += 1
            if st['repeat'] > 20000: break
            continue
        seen.add(A); R = (U-A) | {c}; T1 = match(R-{c, d}, rnd)
        if T1 is None: continue
        T2 = match(R-{c, g}, rnd)
        if T2 is None: st['only c-d'] += 1; continue
        # the holes must be partners of other lowest cells
        mate = {}; V = set(low) | A
        def aug(b, vis):
            for e in E:
                a = add(b, tuple(-v for v in e))
                if a in lows and a not in vis:
                    vis.add(a)
                    if a not in mate or aug(mate[a], vis): mate[a] = b; return True
            return False
        lows = set(low)
        if not all(aug(b, set()) for b in A): st['holes not partners'] += 1; continue
        T = {**T1, c: d, d: c}; dirs, ok = test(R, T, c, rnd, st); l = linked(R, T, c, 0, 1, rnd); st['both', l or 'none', 'joined' if ok else 'NOT JOINED'] += 1
        if not ok: print('COUNTEREXAMPLE', 'holes', sorted(A), 'directions', dirs, flush=True); break
print('  sets tried', len(seen), {str(a): b for a, b in sorted(st.items(), key=str)}, flush=True)
