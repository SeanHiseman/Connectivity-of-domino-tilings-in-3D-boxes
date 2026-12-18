# Hard test of the Link Claim where random regions almost never go: a big sealed triangle at c.
# c has distances D = (Da, Db, Dm) to the far walls, c_m >= Da+Db-1.  U = cells of level >= s+1, minus a random staircase part away from X, d, g.
# X = {level s+1, a, b >= 1} is kept, and no lowest cell touches X.  Some other lowest cells (a < 0 or b < 0) are kept too.
# The holes are the blacks of level s+1 left over by a random matching that covers all whites, all higher blacks and X.  This family contains more
# regions than peeling a box can produce, so a failure would still have to be checked for being reachable.
# usage: python stress_sealed.py seconds seed [minimum of Da, Db]
import sys, random, time
from collections import Counter
from stairs import E, D6, add, box, match, has
from order import linked
def cover(R, must, whites, rnd=random):
    """random matching of R that covers the blacks `must` and then all `whites`, or None"""
    mate = {}
    for side in (must, whites):
        side = list(side); rnd.shuffle(side)
        for c in side:
            if c in mate: continue
            prev = {}; todo = [c]; end = None
            for a in todo:
                # an augmenting path may end at a free partner, or (even path) at a covered cell of the same side that need not be covered
                nb = [add(a, e) for e in D6]; rnd.shuffle(nb)
                for w in nb:
                    if w in R and w not in prev:
                        prev[w] = a
                        if w not in mate: end = w; break
                        todo.append(mate[w])
                if end: break
            if not end: return None
            w = end
            while True:
                a = prev[w]; nxt = mate.get(a); mate[a] = w; mate[w] = a
                if a == c: break
                w = nxt
    return mate
if __name__ == '__main__':
    sec, seed = float(sys.argv[1]), int(sys.argv[2]); low = int(sys.argv[3]) if len(sys.argv) > 3 else 1; rnd = random.Random(seed); t0 = time.time(); st = Counter(); PAIRS = ((0, 1), (0, 2), (1, 2))
    while time.time()-t0 < sec:
        Da, Db = rnd.randrange(low, 5), rnd.randrange(low, 5); Dm = rnd.randrange(0, 4); c = (rnd.randrange(4), rnd.randrange(4), Da+Db-1+rnd.randrange(2)); s = sum(c); B = box(c[0]+Da+1, c[1]+Db+1, c[2]+Dm+1)
        if len(B) > 420: continue
        d, g, f = (add(c, e) for e in E); X = {x for x in B if sum(x) == s+1 and x[0] > c[0] and x[1] > c[1]}; U = {x for x in B if sum(x) > s}; gone = {x for x in B if sum(x) <= s}; q = rnd.choice((0, 0, .2, .5))
        for t in range(s+1, s+4):
            for x in [x for x in B if sum(x) == t]:
                if x not in X and x not in (d, g) and rnd.random() < q and all(min(w) < 0 or w in gone for w in (add(x, e) for e in D6[3:])): gone.add(x); U.discard(x)
        C = {x for x in B if sum(x) == s and x != c and not (x[0] >= c[0] and x[1] >= c[1]) and rnd.random() < rnd.choice((0, .2, .5, 1)) and all(add(x, e) in U or add(x, e) not in B for e in E)}
        R0 = U | C | {c}; blacks = [x for x in U if (sum(x)-s) % 2]; must = [x for x in blacks if sum(x) > s+1 or x in X]; whites = [x for x in R0 if (sum(x)-s) % 2 == 0 and x != c]
        T = cover(R0-{c, d}, must+([g] if rnd.random() < .7 else []), whites, rnd)
        if T is None: st['no tiling'] += 1; continue
        R = {x for x in R0 if x in T} | {c, d}; T = {**T, c: d, d: c}; dirs = [m for m in range(3) if has(R, T, [(c, add(c, E[m]))], rnd)]
        if len(dirs) < 2: st['one direction'] += 1; continue
        res = {(i, j): linked(R, T, c, i, j, rnd) for i, j in PAIRS if i in dirs and j in dirs}; comp = {m: m for m in dirs}
        for (i, j), l in res.items():
            if l: a, b = comp[i], comp[j]; comp = {m: a if v == b else v for m, v in comp.items()}
        joined = len(set(comp.values())) == 1; st['directions', tuple(m+1 for m in dirs), 'links', tuple(res.values()), 'joined' if joined else 'NOT JOINED'] += 1
        if (0, 1) in res: st['both c-d and c-g, distances', tuple(sorted((Da, Db))), 'D_m', Dm] += 1
        if not joined: print('NOT JOINED', 'box', tuple(v+1 for v in max(B)), 'c', c, 'D', (Da, Db, Dm), 'dirs', dirs, 'lowest', sorted(C), 'gone above', sorted(x for x in gone if sum(x) > s), 'holes', sorted(x for x in U if x not in R), flush=True)
    print(*(f'{a}: {b}' for a, b in sorted(st.items(), key=str)), sep='\n', flush=True)
