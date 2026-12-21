"""How many non-planar moves raise (Phi, jewels) at a stuck class of positive excess?

Moves keep the number of crossings. Planar flips are free: they stay inside a class (classes.py).
Depth d means that d other moves reach an alternating cancellation or a lexicographically larger
pair, and that fewer do not. Depth 0 (samples only): planar flips alone reach a cancellation.

usage: python -B growth.py AxB workers [stride]          every class (or every stride-th)
       python -B growth.py sample AxB N workers seed     random stuck windows on 2x7, 3x5 or 4x4,
                                                         also tested against rule.py
"""
import json, os, random, sys, time
from collections import Counter
from multiprocessing import Pool
from classes import Classes, classes
from rule import Rule, orbits, size
from window import Base


def key(K, c):
    f = K.phi(c[0], c[1], c[3])
    # jewels = 2s - 2D - 2|I| - 2|J|: compare by -(D + |I| + |J|), D fixed
    return f, -size(c[1])-size(c[3])


def grow(K, c, cap=5, limit=3000):
    """(depth, growing exits). Depth None: component exhausted; negative: unresolved."""
    f = key(K, c)
    seen, layer = {c}, [c]
    for d in range(1, cap+1):
        nxt, n = [], 0
        for u in layer:
            for v in K.next(u):
                if v not in seen:
                    seen.add(v)
                    if key(K, v) > f:
                        n += 1
                    else:
                        nxt.append(v)
        if n:
            return d, n
        if len(seen) > limit:
            return -d, 0
        layer = nxt
        if not layer:
            return None, 0
    return -cap, 0


K = None
def start(a, b):
    global K
    K = Classes(a, b)


def job(args):
    M, w, i, n, stride = args
    st, bad = Counter(), []
    for k, (x, c) in enumerate(classes(K, M)):
        if k % (n*stride) == i*stride:
            d = grow(K, c)[0]
            st[d] += w*x
            if d != 1:
                bad.append((d, c))
    K.trim()
    return st, bad[:20]


def exhaustive(a, b, workers, stride):
    t0 = time.time()
    st, bad = Counter(), []
    jobs = [(M, w, j, 4, stride) for M, w in sorted(orbits(Base(a, b)), key=lambda x: size(x[0])) for j in range(4)]
    with Pool(workers, start, (a, b)) as pool:
        for s, f in pool.imap_unordered(job, jobs):
            st.update(s)
            bad += f
    print(f'{a}x{b} stride {stride} stuck classes {sum(st.values())} depth for (Phi, jewels)',
          {str(k): v for k, v in sorted(st.items(), key=str)}, 'seconds', round(time.time()-t0, 1), flush=True)
    os.makedirs('out', exist_ok=True)
    json.dump(bad[:200], open(f'out/growth_{a}x{b}.json', 'w'))


# random stuck windows of a base too large to enumerate
COUNT = {'3x5': 152446088, '4x4': 1148026806, '2x7': 12072844}      # from count.py
R = None
def sample_start(a, b):
    global R, K
    R, K = Rule(a, b), Classes(a, b)


def groups(B, M):
    """availability mask -> excess -> list of (I, O) without doubles"""
    G = {}
    for I in B.matchings(B.full & ~M):
        g = G.setdefault(B.avail(M, I), {})
        for O in B.matchings(M | B.cover(I)):
            if not I & O:
                g.setdefault(size(O)-size(I), []).append((I, O))
    return G


def sample_job(args):
    M, w, rate, seed = args
    rng = random.Random(seed*1000003+M)
    B = R.B
    G = groups(B, M)
    total, picks = 0, []
    memo = {}
    for A, g in G.items():
        for A2, h in G.items():
            n = sum(len(x)*len(y) for d, x in g.items() for e, y in h.items() if d+e > 0)
            if not n:
                continue
            k = A & A2
            if k not in memo:
                memo[k] = B.reach.__wrapped__(B, M, k)[0]
            if memo[k]:
                continue
            total += n
            m = n*w*rate
            m = int(m)+(rng.random() < m-int(m))
            for _ in range(m):
                r = rng.randrange(n)
                for d, x in g.items():
                    for e, y in h.items():
                        if d+e > 0:
                            if r < len(x)*len(y):
                                picks.append((M, *x[r//len(y)], *y[r % len(y)]))
                                r = 10**18
                            else:
                                r -= len(x)*len(y)
    st, bad = Counter(), []
    for t in picks:
        R.memo.clear()
        c = R.cost(t)
        k = K.canon(t)
        d = 0 if K.phi(k[0], k[1], k[3]) == 10**6 else grow(K, k)[0]
        st['rule', c] += 1
        st['growth', d] += 1
        if c is None or d is None or not 0 <= d <= 2:
            bad.append((c, d, t))
    K.trim()
    return total*w, st, bad


def sample(base, N, workers, seed):
    t0 = time.time()
    a, b = map(int, base.split('x'))
    st, bad, total = Counter(), [], 0
    jobs = [(M, w, N/COUNT[base], seed) for M, w in sorted(orbits(Base(a, b)), key=lambda x: size(x[0]))]
    with Pool(workers, sample_start, (a, b)) as pool:
        for n, s, f in pool.imap_unordered(sample_job, jobs):
            total += n
            st.update(s)
            bad += f
    assert total == COUNT[base]
    print(base, 'stuck', total, 'sample', sum(v for k, v in st.items() if k[0] == 'rule'),
          {str(k): v for k, v in sorted(st.items(), key=str)}, 'exceptions', bad, 'seconds', round(time.time()-t0, 1), flush=True)


if __name__ == '__main__':
    if sys.argv[1] == 'sample':
        sample(sys.argv[2], *map(int, sys.argv[3:6]))
    else:
        exhaustive(*map(int, sys.argv[1].split('x')), int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else 1)
