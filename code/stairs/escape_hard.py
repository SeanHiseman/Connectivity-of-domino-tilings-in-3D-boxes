# As escape_many.py, but the peeled cells are chosen against us: as few as possible in the corner sector of c that seals it
# (cells u with u_i <= c_i, u_j <= c_j), so that no cell can enter the sealing triangle X.      usage: python escape_hard.py file maxnodes maxstates
import sys, ast
from collections import Counter
file, cap, most = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); rows = [ast.literal_eval(r) for r in open(file)]; t = rows[0][0]
sys.argv = [sys.argv[0], str(t), '0', '1', '1']
from escape import *
st = Counter(); rnd.shuffle(rows); shown = 0
for _, C, H, c in rows[:most]:
    C, H = set(C), set(H); M = solve(BK | H, WU | C); holes = sorted(set(L)-H); dirs, links, ok = analyse(C, H, M, c)
    for (i, j), l in links.items():
        if l: continue
        X = {u for u in L if u[i] < c[i] and u[j] < c[j]}; kind = 'case I' if X <= H and not any(u != c and u[i] <= c[i] and u[j] <= c[j] for u in C) else 'other'
        inside = lambda u: u[i] <= c[i] and u[j] <= c[j]; pm = {}
        def hm(v, vis, allowed):
            for u in down(v):
                if u in allowed and u not in vis:
                    vis.add(u)
                    if u not in pm or hm(pm[u], vis, allowed): pm[u] = v; return True
            return False
        low = [u for u in LT if u not in C]; rnd.shuffle(low); out = {u for u in low if not inside(u)}; late = [v for v in holes if not hm(v, set(), out)]; assert all(hm(v, set(), set(low)) for v in late)
        n_in = sum(map(inside, pm)); ends = []
        for m in (i, j): S = solve(BK | H-{minus(c, m)}, (WU | C)-{c}, M); ends.append({**{x: S[x] for x in C if x != c}, c: minus(c, m), **pm})
        path, n = search(ends[0], ends[1], cap); st[kind, 'peeled cells in the sector', n_in, 'path', len(path)-1 if path else None] += 1
        if path and shown < 4 and kind == 'case I' and n_in == 0:
            shown += 1; print('c', c, 'H', sorted(H), 'layer', sorted(ends[0].items())); [print('     ', [(x, a[x], '->', b[x]) for x in a if a[x] != b[x]]) for a, b in zip(path, path[1:])]
        if not path: print('NOT FOUND', kind, 't', t, 'c', c, (i, j), 'C', sorted(C), 'H', sorted(H), 'peeled', sorted(pm.items()), 'searched', n, flush=True)
print('t', t, *(f'\n  {a}: {b}' for a, b in sorted(st.items(), key=str)), flush=True)
