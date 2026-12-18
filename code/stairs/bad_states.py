# States in far-corner coordinates (no low walls): C = remaining cells of layer t, H = cells of layer t-1 that are not holes, all layers <= t-2 full.
# For each state and each c in C: are the possible directions of c joined by single moves?   Reports failures by D = c, and states where no c works.
# usage: python bad_states.py t seconds seed maxC
import os, sys, random, time
from collections import Counter
from octant import layer, up, down, draw
t, sec, seed, maxC = int(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]); rnd = random.Random(seed); t0 = time.time(); st = Counter(); fails = Counter(); shown = 0
WU = {u for l in range(t-2, -1, -2) for u in layer(l)}; BK = {u for l in range(t-3, -1, -2) for u in layer(l)}; L = layer(t-1); LT = layer(t); beta = t*t//4
FAR = tuple(map(int, os.environ['FAR'].split(','))) if 'FAR' in os.environ else (t, t, t)  # optional low walls: box with far corner distances FAR
WU, BK = ({u for u in S if all(x <= y for x, y in zip(u, FAR))} for S in (WU, BK)); L, LT = ([u for u in S if all(x <= y for x, y in zip(u, FAR))] for S in (L, LT))
def solve(black, white, mate=None):
    """perfect matching white -> black or None; starts from the valid part of mate"""
    if len(black) != len(white): return None
    mate = {w: x for w, x in (mate or {}).items() if w in white and x in black}; inv = {x: w for w, x in mate.items()}
    for x0 in black:
        if x0 in inv: continue
        prev = {}; todo = [x0]; end = None
        for x in todo:
            for w in up(x)+down(x):
                if w in white and w not in prev:
                    prev[w] = x
                    if w not in mate: end = w; break
                    todo.append(mate[w])
            if end: break
        if not end: return None
        while end: x = prev[end]; nxt = inv.get(x); mate[end] = x; inv[x] = end; end = nxt
    return mate
def analyse(C, H, M, c):
    """directions of c and the links between them"""
    B, W = BK | H, WU | C; a = lambda *m: tuple(v-(n in m) for n, v in enumerate(c)); dirs = [m for m in range(3) if c[m] and a(m) in H and solve(B-{a(m)}, W-{c}, M) is not None]; links = {}
    for i, j in ((0, 1), (0, 2), (1, 2)):
        if i not in dirs or j not in dirs: continue
        k = 3-i-j; d, g, p = a(i), a(j), a(i, j); lk = None
        if solve(B-{d, g}, W-{c, p}, M) is not None: lk = 'a'
        if not lk and c[k]:
            h, b, r = a(j, k), a(i, k), a(0, 1, 2)
            if solve(B-{d, g, r}, W-{c, h, b}, M) is not None: lk = 'b'
        if not lk:
            e = lambda u, m: tuple(v+(n == m) for n, v in enumerate(u)); l = e(p, k); u, v = e(l, j), e(l, i)
            if l in H and u in C and v in C and solve(B-{d, l, g}, W-{c, u, v}, M) is not None: lk = 'd'
        links[i, j] = lk
    comp = {m: m for m in dirs}
    for (i, j), l in links.items():
        if l: x, y = comp[i], comp[j]; comp = {m: x if v == y else v for m, v in comp.items()}
    return dirs, links, len(set(comp.values())) <= 1
if __name__ == '__main__':
    while time.time()-t0 < sec:
        n = rnd.randrange(1, maxC+1); w = [rnd.choice((0, 0, 1, 3)) for _ in range(3)]; key = {u: sum(x*y for x, y in zip(w, u))+rnd.random()*rnd.choice((.5, 2, 6)) for u in L}
        c0 = rnd.choice(LT); near = sorted(LT, key=lambda u: max(abs(x-y) for x, y in zip(u, c0))+rnd.random()*rnd.choice((.5, 3))); C = set(near[:n]); order = sorted(L, key=key.get); H = set(); M = solve(BK, set(list(WU)[:0]), None)
        # greedy basis: cover all whites WU + C by BK and blacks of layer t-1 in the order `order`
        mate = {}; inv = {}; W = WU | C
        def aug(x0):
            prev = {}; todo = [x0]
            for x in todo:
                for q in up(x)+down(x):
                    if q in W and q not in prev:
                        prev[q] = x
                        if q not in mate:
                            while q: x = prev[q]; nxt = inv.get(x); mate[q] = x; inv[x] = q; q = nxt
                            return True
                        todo.append(mate[q])
            return False
        for x in BK: aug(x)
        for x in order:
            if len(mate) == len(W): break
            if aug(x): H.add(x)
        if len(mate) < len(W): st['no state'] += 1; continue
        st['states'] += 1; res = {c: analyse(C, H, mate, c) for c in C}; bad = [c for c in C if not res[c][2]]
        for c in bad: fails[tuple(sorted(c))] += 1
        if bad: st['some c fails', 'no c works' if len(bad) == len(C) else 'another c works', 'size of C', n] += 1
        if bad and len(bad) == len(C) and shown < 3: shown += 1; print('NO CELL WORKS: C', sorted(C)); print('\n'.join(draw(H, t-1)), flush=True)
    print('t', t, *(f'\n  {a}: {b}' for a, b in sorted(st.items(), key=str)), '\n  failing cells (sorted distances):', dict(sorted(fails.items())), flush=True)
