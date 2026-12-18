# Basic case in far-corner coordinates: only c = (Di, Dj, Dk) is left on layer t = Di+Dj+Dk, H = the cells of layer t-1 that are not holes, |H| = rank+1.
# Which links exist between d = c-e1 and g = c-e2 when both are possible?  a: g-p;  b: g-h, b-r;  via f: g-h, b-f.   No low walls (full triangle layers).
# usage: python single.py seconds seed maxt [sealed]     sealed: X = {u1 < Di, u2 < Dj} is put into H (Case I)
import sys, random, time
from collections import Counter
from octant import layer, up, down
def whites_blacks(t):
    return [u for l in range(t-2, -1, -2) for u in layer(l)], [u for l in range(t-3, -1, -2) for u in layer(l)]
def matching(blacks, whites, t, rnd, start=None):
    """dict white -> black matching all blacks, or None"""
    mate = {w: x for w, x in (start or {}).items() if w in whites and x in blacks}; done = set(mate.values())
    for x0 in blacks:
        if x0 in done: continue
        prev = {}; todo = [x0]; end = None
        for x in todo:
            nb = up(x)+(down(x) if sum(x) < t-1 else []); rnd.shuffle(nb)
            for w in nb:
                if w in whites and w not in prev:
                    prev[w] = x
                    if w not in mate: end = w; break
                    todo.append(mate[w])
            if end: break
        if not end: return None
        while end:
            x = prev[end]; nxt = next((w for w, y in mate.items() if y == x), None); mate[end] = x; end = nxt
    return mate
if __name__ == '__main__':
    sec, seed, maxt = float(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); sealed = 'sealed' in sys.argv; rnd = random.Random(seed); t0 = time.time(); st = Counter(); bad = []
    while time.time()-t0 < sec:
        D = tuple(rnd.randrange(1, maxt) for _ in range(3)); t = sum(D)
        if t > maxt: continue
        a = lambda *m: tuple(v-(n in m) for n, v in enumerate(D)); d, g, f, p, b, h, r = a(0), a(1), a(2), a(0, 1), a(0, 2), a(1, 2), a(0, 1, 2)
        Wl, Bl = whites_blacks(t); W, Bk = set(Wl), set(Bl); L = layer(t-1); beta = t*t//4; w = [rnd.choice((0, 0, 1, 3)) for _ in range(3)]; key = {u: sum(x*y for x, y in zip(w, u))+rnd.random()*rnd.choice((.5, 2, 6)) for u in L}
        must = {g}|({u for u in L if u[0] < D[0] and u[1] < D[1]} if sealed else set()); order = sorted(must)+sorted(set(L)-must-{d}, key=key.get); M = matching(Bk, W, t, rnd); H = set()
        for x in order:
            if len(H) == beta: break
            N = matching(Bk | H | {x}, W, t, rnd, M)
            if N: M = N; H.add(x)
            elif x in must: break
        if len(H) < beta: st['no H'] += 1; continue
        ok = lambda out, whites: matching((Bk | H | {d})-set(out), W-set(whites), t, rnd, M) is not None
        if not ok([g], []): st['only d'] += 1; continue
        res = ('a' if ok([d, g], [p]) else '-', 'b' if ok([d, g, r], [h, b]) else '-', ('f' if ok([d, g, f], [h, b]) else '-') if f in H else 'hole'); fp = 'f possible' if f in H and ok([f], []) else 'f not possible'
        st['links', res, fp] += 1
        if res[0] == '-' and res[1] == '-': st['no flip, no trit', D] += 1
        if res == ('-', '-', 'hole') or res == ('-', '-', '-'):
            st['BAD', D] += 1
            if st['shown'] < 400: st['shown'] += 1; bad.append((len(L), D, sorted(H | {d})))
    for n, D, H in sorted(bad)[:8]: print('BAD', 'D', D, 'H', H)
    print(*(f'{a}: {b}' for a, b in sorted(st.items(), key=str)), sep='\n', flush=True)
