# For every failing state dumped by corner_first.py (DUMP=file): is there a path of single moves from c-d to c-g when the peeled cells may move too?
# usage: python escape_many.py file maxnodes maxstates
import sys, ast
from collections import Counter
file, cap, most = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); rows = [ast.literal_eval(r) for r in open(file)]; t = rows[0][0] if rows else 2
sys.argv = [sys.argv[0], str(t), '0', '1', '1']
from escape import *
st = Counter(); rnd.shuffle(rows)
for _, C, H, c in rows[:most]:
    C, H = set(C), set(H); M = solve(BK | H, WU | C); holes = set(L)-H
    for trial in range(2):
        pm = {}
        def hm(v, vis):
            ds = [u for u in down(v) if u in set(LT) and u not in C]; rnd.shuffle(ds)
            for u in ds:
                if u not in vis:
                    vis.add(u)
                    if u not in pm or hm(pm[u], vis): pm[u] = v; return True
            return False
        hs = list(holes); rnd.shuffle(hs); assert all(hm(v, set()) for v in hs)
        dirs, links, ok = analyse(C, H, M, c); ends = []
        for m in dirs: S = solve(BK | H-{minus(c, m)}, (WU | C)-{c}, M); ends.append({**{x: S[x] for x in C if x != c}, c: minus(c, m), **pm})
        for (i, j), l in links.items():
            if l: continue
            path, n = search(ends[dirs.index(i)], ends[dirs.index(j)], cap); key = tuple(sorted(c)), len(C); st['path length', len(path)-1 if path else None] += 1
            if path: st['other cells used', len({x for a, b in zip(path, path[1:]) for x in a if a[x] != b[x]}-{c})] += 1
            else: st['NOT FOUND', key] += 1; print('NOT FOUND', (t, sorted(C), sorted(H), c), sorted(pm.items()), flush=True)
print('t', t, 'states', min(len(rows), most), 'of', len(rows), *(f'\n  {a}: {b}' for a, b in sorted(st.items(), key=str)), flush=True)
