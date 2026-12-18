# Check of Lemma W and Lemma W' (STAIRS.md) on random tilings of regions with a sealed triangle.  Coordinates (a, b, m) relative to c, Db <= Da.
#  S = blacks with a, b >= 1, m <= 0, level l >= 3 (relative to s), 2b >= l+1;   Q = whites with a, b >= 1, m <= 0, level >= 4, 2b >= level.
#  J = {a <= 0, b >= 1, m <= 0} + S + Q.   Claims: |S|-|Q| = floor(Db^2/4);  a black of J is matched inside J, to c, or straight up out of m = 0.
#  If Dm = 0: the net number n of dominoes (0,b,m) white - (1,b,m) black minus (0,b,m) black - (1,b,m) white is floor(Db^2/4).
# usage: python wall_lemma.py seconds seed
import sys, random, time
from collections import Counter
from stairs import E, D6, add, box, match
from stress_sealed import cover
sec, seed = float(sys.argv[1]), int(sys.argv[2]); rnd = random.Random(seed); t0 = time.time(); st = Counter()
while time.time()-t0 < sec:
    Db = rnd.randrange(1, 6); Da = rnd.randrange(Db, 7); Dm = rnd.choice((0, 0, 1, 2)); c = (rnd.randrange(4), rnd.randrange(4), Da+Db-1+rnd.randrange(2)); s = sum(c); B = box(c[0]+Da+1, c[1]+Db+1, c[2]+Dm+1)
    if len(B) > 700: continue
    rel = lambda x: (x[0]-c[0], x[1]-c[1], x[2]-c[2]); X = {x for x in B if sum(x) == s+1 and x[0] > c[0] and x[1] > c[1]}
    C = {x for x in B if sum(x) == s and x != c and not (x[0] >= c[0] and x[1] >= c[1]) and rnd.random() < rnd.choice((0, .3, 1))}; R0 = {x for x in B if sum(x) > s} | C | {c}
    blacks = [x for x in R0 if (sum(x)-s) % 2]; whites = [x for x in R0 if (sum(x)-s) % 2 == 0]; T = cover(R0, [x for x in blacks if sum(x) > s+1 or x in X], whites, rnd)
    if T is None: st['no tiling'] += 1; continue
    P = {x for x in B if all(v >= 1 for v in rel(x)[:2]) and rel(x)[2] <= 0}; lev = lambda x: sum(x)-s
    S = {x for x in P if lev(x) % 2 and lev(x) >= 3 and 2*rel(x)[1] >= lev(x)+1}; Q = {x for x in P if lev(x) % 2 == 0 and lev(x) >= 4 and 2*rel(x)[1] >= lev(x)}; q = Db*Db//4
    J = {x for x in T if rel(x)[0] <= 0 and rel(x)[1] >= 1 and rel(x)[2] <= 0} | S | Q; st['|S|-|Q| right', len(S)-len(Q) == q] += 1
    st['X goes up', all(T[x] == add(x, E[2]) for x in X)] += 1
    st['blacks of J leave only to c or up', all(T[x] in J or T[x] == c or rel(x)[2] == 0 and T[x] == add(x, E[2]) for x in J if lev(x) % 2)] += 1
    if Dm == 0:
        n = sum((1 if lev(x) % 2 == 0 else -1) for x in T if rel(x)[0] == 0 and rel(x)[1] >= 1 and rel(T[x])[0] == 1); st['Dm = 0, n right', n == q, 'q', q] += 1
print(*(f'{a}: {b}' for a, b in sorted(st.items(), key=str)), sep='\n', flush=True)
