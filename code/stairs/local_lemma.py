# Test of the Local Lemma (STAIRS.md).  W a filter, T1, T2 tilings, c a lowest cell with T1(c) = c+e_i, T2(c) = c+e_j, i != j.  Every other lowest cell
# may only use its partner in T1 or in T2.  Then link (a), (b), (c) or (d) exists.
# usage: python local_lemma.py all L M N [max tilings]      every filter of the box, every pair of lowest-level matchings
#        python local_lemma.py random L M N seconds seed
import sys, random, time
from collections import Counter
from itertools import product
from stairs import E, add, box, match, options, random_filter
def check(W, T1, T2, C, rnd, st):
    allowed = {a: {T1[a], T2[a]} for a in C}
    for c in C:
        if T1[c] == T2[c]: continue
        i, j = (next(m for m in range(3) if add(c, E[m]) == T[c]) for T in (T1, T2)); al = {a: v for a, v in allowed.items() if a != c}
        r = options(W, T1, c, i, j, rnd, al); st['link', r or 'NONE'] += 1
        if not r: print('COUNTEREXAMPLE', 'c', c, 'lowest', [(a, T1[a], T2[a]) for a in C], 'W', sorted(W), flush=True)
def partitions(L, M, N):
    h = {}
    def rec(i):
        if i == L*M: yield dict(h); return
        x, y = divmod(i, M)
        for v in range(min(h[x-1, y] if x else N, h[x, y-1] if y else N)+1): h[x, y] = v; yield from rec(i+1)
    yield from rec(0)
def lowest_matchings(W, C, rnd):
    """all ways to tile the lowest level that extend to W, each with one tiling"""
    out = []
    def rec(i, M, used):
        if i == len(C):
            T = match(W-set(C)-used, rnd)
            if T is not None: T.update(M); T.update({b: a for a, b in M.items()}); out.append(T)
            return
        for e in E:
            b = add(C[i], e)
            if b in W and b not in used: M[C[i]] = b; rec(i+1, M, used | {b}); del M[C[i]]
    rec(0, {}, frozenset()); return out
if __name__ == '__main__':
    mode, L, M, N = sys.argv[1], *map(int, sys.argv[2:5]); B = box(L, M, N); st = Counter(); t0 = time.time()
    if mode == 'all':
        rnd = random.Random(1); cap = int(sys.argv[5]) if len(sys.argv) > 5 else 10**9
        for h in partitions(L, M, N):
            W = {x for x in B if x[2] >= h[x[:2]]}
            if not W or sum((-1)**sum(x) for x in W): continue
            s = min(map(sum, W)); C = sorted(x for x in W if sum(x) == s); Ts = lowest_matchings(W, C, rnd)
            if len(Ts) > cap: st['filters skipped'] += 1; continue
            if Ts: st['filters'] += 1; st['matchings'] += len(Ts)
            for a in range(len(Ts)):
                for b in range(a): check(W, Ts[a], Ts[b], C, rnd, st)
    else:
        rnd = random.Random(int(sys.argv[6]))
        while time.time()-t0 < float(sys.argv[5]):
            W = random_filter(B, rnd); T1 = match(W, rnd) if W else None
            if not T1: continue
            s = min(map(sum, W)); C = [x for x in W if sum(x) == s]; T2 = match(W, rnd); st['pairs of tilings'] += 1; check(W, T1, T2, C, rnd, st)
    print(mode, (L, M, N), {str(a): b for a, b in sorted(st.items(), key=str)}, f'{time.time()-t0:.0f}s', flush=True)
