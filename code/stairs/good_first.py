# Peel by a rule that depends only on the set C_R of remaining lowest cells.  A cell c of C_R is GOOD if
#  (1) for no k are both c+e_i-e_k and c+e_j-e_k in C_R (c is not part of a full ring of three lowest cells), and
#  (2) for every pair (i, j) with s+1 >= far_i+far_j some other cell of C_R has x_i >= c_i and x_j >= c_j (then no sealed triangle, Lemma S).
# Test: at good cells flips alone join all directions.  Then print the leftover sets without good cells.
# usage: python good_first.py L M N seconds seed show
import sys, random, time
from collections import Counter
from stairs import E, add, box, match, has
from order import linked
L, M, N, sec, seed, show = map(int, sys.argv[1:7]); B = box(L, M, N); rnd = random.Random(seed); t0 = time.time(); st = Counter(); far = (L-1, M-1, N-1); PAIRS = ((0, 1), (0, 2), (1, 2)); left = Counter()
def sub(a, b): return tuple(p-q for p, q in zip(a, b))
def good(c, C, s):
    for i, j in PAIRS:
        k = 3-i-j
        if sub(add(c, E[i]), E[k]) in C and sub(add(c, E[j]), E[k]) in C: return False
        if s+1 >= far[i]+far[j] and not any(x != c and x[i] >= c[i] and x[j] >= c[j] for x in C): return False
    return True
def links(R, T, c):
    dirs = [m for m in range(3) if has(R, T, [(c, add(c, E[m]))], rnd)]; return dirs, {(i, j): linked(R, T, c, i, j, rnd) for i, j in PAIRS if i in dirs and j in dirs}
def flips_enough(dirs, res): return len(dirs) < 2 or sum(v == 'a' for v in res.values()) >= len(dirs)-1
while time.time()-t0 < sec:
    R = set(B); T = match(B, rnd)
    for s in range(sum(far)):
        C = {x for x in R if sum(x) == s}; seen_end = False
        while C:
            G = [c for c in C if good(c, C, s)]
            if G: c = rnd.choice(G); dirs, res = links(R, T, c); st['good cell', 'flips enough' if flips_enough(dirs, res) else 'FLIPS NOT ENOUGH'] += 1
            else:
                if not seen_end: seen_end = True; left[len(C)] += 1
                al = {c: links(R, T, c) for c in C}; ok = [c for c in C if flips_enough(*al[c])]; st['no good cell', 'flips enough somewhere' if ok else 'flips enough nowhere', 'size', len(C)] += 1
                if not ok and st['shown'] < show: st['shown'] += 1; print('  s', s, 'far', far, [(c, 'D', sub(far, c), {(i+1, j+1): v for (i, j), v in al[c][1].items()}) for c in sorted(C)], flush=True)
                c = rnd.choice(ok or sorted(C)); dirs = al[c][0]
            R -= {c, add(c, E[rnd.choice(dirs)])}; C.discard(c); T = match(R, rnd, {a: b for a, b in T.items() if a in R and b in R})
print((L, M, N), *(f'\n   {a}: {b}' for a, b in sorted(st.items(), key=str)), '\n   size of the leftover set:', dict(sorted(left.items())), flush=True)
