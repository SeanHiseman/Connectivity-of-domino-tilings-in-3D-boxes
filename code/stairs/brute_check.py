# Independent check of `linked` (order.py) and of Theorem R: list all tilings of a region, find flips and trits directly as symmetric differences of two or
# three dominoes inside a 2x2x1 block or a 2x2x2 cube, and compare.  Regions: random staircase regions with random earlier partners.
# usage: python brute_check.py L M N seconds seed
import sys, random, time
from collections import Counter
from stairs import E, add, box, match, has, random_filter
from order import linked
L, M, N, sec, seed = map(int, sys.argv[1:6]); B = box(L, M, N); rnd = random.Random(seed); t0 = time.time(); st = Counter()
def tilings(R, cap):
    out = []
    def rec(left, tl):
        if len(out) > cap: return
        if not left: out.append(frozenset(tl)); return
        x = min(left, key=lambda v: (sum(v), v))
        for e in E:
            y = add(x, e)
            if y in left: rec(left-{x, y}, tl+[(x, y)])
    rec(frozenset(R), []); return out
def single_move(A, Bt):
    a, b = A-Bt, Bt-A
    if len(a) not in (2, 3): return False
    cells = [x for dom in a for x in dom]; spans = sorted(max(x[m] for x in cells)-min(x[m] for x in cells) for m in range(3))
    return spans == ([0, 1, 1] if len(a) == 2 else [1, 1, 1])
while time.time()-t0 < sec:
    W = random_filter(B, rnd); T = match(W, rnd) if W else None
    if not T: continue
    s = min(map(sum, W)); C = sorted(x for x in W if sum(x) == s); R = set(W)
    for c in C:
        ts = tilings(R, 400)
        if len(ts) > 400: st['too many tilings'] += 1
        else:
            part = lambda t: next(y for x, y in t if x == c); cls = {}
            for t in ts: cls.setdefault(part(t), []).append(t)
            for i, j in ((0, 1), (0, 2), (1, 2)):
                d, g = add(c, E[i]), add(c, E[j])
                if d in cls and g in cls: st['links agree', (linked(R, T, c, i, j, rnd) is not None) == any(single_move(a, b) for a in cls[d] for b in cls[g])] += 1
            st['possible directions agree', set(cls) == {add(c, e) for e in E if has(R, T, [(c, add(c, e))], rnd)}] += 1
            seen = {ts[0]}; todo = [ts[0]]
            for a in todo:
                for b in ts:
                    if b not in seen and single_move(a, b): seen.add(b); todo.append(b)
            st['region connected', len(seen) == len(ts)] += 1
        m = rnd.choice([m for m in range(3) if has(R, T, [(c, add(c, E[m]))], rnd)]); R -= {c, add(c, E[m])}; T = match(R, rnd, {a: b for a, b in T.items() if a in R and b in R})
        if not R: break
print((L, M, N), {str(a): b for a, b in sorted(st.items(), key=str)}, flush=True)
