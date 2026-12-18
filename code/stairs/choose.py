# Free choice of the next cell.  Regions: levels >= s+1 of a full box without holes A', plus a set C_R of level-s cells (any subset may be left).
# For every cell c of C_R: are its possible directions joined by flips only?  by single moves?   Count regions with no flip-only cell and show them.
# usage: python choose.py L M N seconds seed show
import sys, random, time
from collections import Counter
from stairs import E, add, box, match, has
from order import linked
L, M, N, sec, seed, show = map(int, sys.argv[1:7]); B = box(L, M, N); rnd = random.Random(seed); t0 = time.time(); st = Counter(); far = (L-1, M-1, N-1); sizes = Counter()
def joined(R, T, c, kinds):
    dirs = [m for m in range(3) if has(R, T, [(c, add(c, E[m]))], rnd)]; comp = {m: m for m in dirs}
    for i, j in ((0, 1), (0, 2), (1, 2)):
        if i in comp and j in comp and comp[i] != comp[j]:
            l = linked(R, T, c, i, j, rnd)
            if l and l in kinds: a, b = comp[i], comp[j]; comp = {m: a if v == b else v for m, v in comp.items()}
    return dirs, len(set(comp.values())) <= 1
while time.time()-t0 < sec:
    T0 = match(B, rnd); s = rnd.randrange(1, sum(far)-1); W = {x for x in B if sum(x) >= s and sum(T0[x]) >= s}; C = [x for x in W if sum(x) == s]
    # peel a random part of C (biased: in a random direction, or anywhere)
    rnd.shuffle(C)
    if rnd.random() < .5: m = rnd.randrange(3); sg = rnd.choice((1, -1)); C.sort(key=lambda x: sg*x[m])
    n = rnd.randrange(len(C)+1); R = set(W); T = {a: b for a, b in T0.items() if a in W}
    for c in C[:n]:
        dirs = [m for m in range(3) if has(R, T, [(c, add(c, E[m]))], rnd)]; R -= {c, add(c, E[rnd.choice(dirs)])}; T = match(R, rnd, {a: b for a, b in T.items() if a in R and b in R})
    C = C[n:]
    if not C: continue
    st['regions'] += 1; good = [c for c in C if joined(R, T, c, 'a')[1]]
    if good: st['has a flip-only cell'] += 1; continue
    ok = [c for c in C if joined(R, T, c, 'abd')[1]]; st['no flip-only cell', 'single moves work at', 'all' if len(ok) == len(C) else 'some' if ok else 'NONE'] += 1; sizes[len(C)] += 1
    if st['shown'] < show: st['shown'] += 1; print('s', s, 'far', far, 'cells', [(c, [m+1 for m in joined(R, T, c, 'a')[0]], [a-b for a, b in zip(far, c)]) for c in C], 'level s+1 left', sorted(x for x in R if sum(x) == s+1), flush=True)
print((L, M, N), {str(a): b for a, b in sorted(st.items(), key=str)}, 'number of lowest cells in bad regions', dict(sorted(sizes.items())), flush=True)
