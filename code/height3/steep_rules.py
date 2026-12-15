# Which choice of steep edge is always a witness?  Evaluates selection rules on
#   exhaustive classes (python steep_rules.py exh L M)  or  random samples (python steep_rules.py rnd L M samples seed).
import sys, random
from collections import Counter
from detour import apply
from random_test import straight
from classlocal import Model, enum_tilings, bfs_classes
from steep_random import mvals, dual, pushes_at, class_has_cut

def records(model, p):
    L, M = model.L, model.M
    W = L + 1
    q0 = model.clean(p)
    ss = model.single_strands(q0)
    h = model.box.height(q0)
    m = mvals(model, q0)
    cache = {}
    def can(c, sign):
        i, j = c % W, c // W
        if i == 0 or j == 0 or i == L or j == M: return True
        if c not in cache: cache[c] = pushes_at(model, q0, ss, h, i, j)
        return sign in cache[c]
    rec = []
    for e, v in m.items():
        if v in (-1, 2):
            c1, c2 = dual(e, W)
            hi, lo = (c1, c2) if h[c1] > h[c2] else (c2, c1)
            rec.append(dict(e=e, m=v, hi=h[hi], lo=h[lo], hig=can(hi, -1), log=can(lo, 1)))
    return rec, q0, m, ss

RULES = {
    'max hi': lambda r: r['hi'], 'min lo': lambda r: -r['lo'],
    'max lo': lambda r: r['lo'], 'min hi': lambda r: -r['hi'],
    'max hi+lo': lambda r: r['hi'] + r['lo'], 'min hi+lo': lambda r: -(r['hi'] + r['lo']),
}

def evaluate(rec, stats):
    stats['classes'] += 1
    wit = [r for r in rec if r['hig'] and r['log']]
    m1 = [r for r in rec if r['m'] == -1]
    stats['LL'] += bool(wit)
    stats['LL with m=-1'] += any(r['m'] == -1 for r in wit)
    bad_sides = sum((not r['hig']) + (not r['log']) for r in rec)
    stats['bad sides < steep edges'] += bad_sides < len(rec)
    bad1 = sum((not r['hig']) + (not r['log']) for r in m1)
    stats['m=-1: bad sides < edges'] += bad1 < len(m1)
    stats['every edge has a good side'] += all(r['hig'] or r['log'] for r in rec)
    for name, key in RULES.items():
        for pool, tag in ((rec, ''), (m1, ' (m=-1 only)')):
            if not pool: continue
            best = max(key(r) for r in pool)
            stats[name + tag] += any(r['hig'] and r['log'] for r in pool if key(r) == best)
    return bool(wit)

def main():
    mode = sys.argv[1]
    L, M = int(sys.argv[2]), int(sys.argv[3])
    model = Model(L, M)
    stats = Counter()
    if mode == 'exh':
        tilings = enum_tilings(L, M)
        for (s0, members, pushes) in bfs_classes(model, tilings):
            rec, q0, m, ss = records(model, tilings[s0])
            if not rec or class_has_cut(model, q0, m, ss): continue
            evaluate(rec, stats)
    else:
        samples, seed = int(sys.argv[4]), int(sys.argv[5])
        random.seed(seed)
        p = straight(model.box)
        for s in range(samples):
            for _ in range(200 * model.box.N):
                u = apply(p, random.choice(model.allcyc), random.randint(0, 1))
                if u is not None: p = list(u)
            rec, q0, m, ss = records(model, p)
            if not rec or class_has_cut(model, q0, m, ss): continue
            evaluate(rec, stats)
    for k in sorted(stats): print(f"  {k}: {stats[k]}")

if __name__ == "__main__":
    main()
