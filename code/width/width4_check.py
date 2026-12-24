"""Checks for WIDTH4.md: the base 4 x b for every b >= 8.  A domino x,y,z,i has its lowest cell at (x,y,z) and points in direction i (0 = x, 1 = y, 2 = z).
  width4_check.py rules [i/k]        every line "t : A" of width4_rules.txt: at most 6 flips and trits inside the cells of A lead to a smaller (Y,X), wherever the lowest floor f of A has f >= t+1
  width4_check.py windows [i/k]      no window of the induction has a tiling.  Glucose refutes one formula per shape of the window and writes a proof, and ../compression/rup checks it.  Needs python-sat.
Lines "t cL cR : A" of width4_statements.txt: in a tiling without rules, A never lies with its top on a floor w >= t with w-l >= cL and w-r >= cR.  l, r = rows between A and the end walls, "-" = no condition, "=k" = exactly k rows.
Window of a statement with top floor w: l and r each 0..3 or 'at least 4'; w = 1..6 with all floors, or 'at least 7' with the top 6 floors.
A hypothesis is used only if its conditions hold for EVERY (w,l,r) of the window class that satisfies the conditions of A and l + r + rows(A) >= 8.
  i/k = part i of k (i from 0)       control=weak: replace the bound 5 of the first statement of WIDTH4.md by 4, must fail       control=five: leave out the rules that need six moves, must fail
  rup=path                           the proof checker, if it is not ../compression/rup/target/debug/rup"""
import sys, os, subprocess, tempfile, time
from itertools import product, combinations
from collections import defaultdict
here = os.path.dirname(os.path.abspath(__file__)); opt = dict(a.split('=', 1) for a in sys.argv[1:] if '=' in a); arg = [a for a in sys.argv[1:] if '=' not in a]
RUP = opt.get('rup') or os.path.join(here, '../compression/rup/target/debug/rup' + ('.exe' if os.name == 'nt' else ''))
R, K, BMIN, FAR = 4, 6, 8, 30                                                 # rows and floors of the windows, least b; FAR stands for 'any larger number'
def cells(d): x, y, z, i = d; return (x, y, z), (x + (i == 0), y + (i == 1), z + (i == 2))
def norm(S, top):                                                             # rows start at 0; top (or bottom) floor is 0
    y0 = min(d[1] for d in S); z0 = (max if top else min)(c[2] for d in S for c in cells(d)); return frozenset((x, y - y0, z - z0, i) for x, y, z, i in S)
fx = lambda S, a: [(a - 1 - x - (i == 0), y, z, i) for x, y, z, i in S]
fy = lambda S: [(x, -y - (i == 1), z, i) for x, y, z, i in S]
nrows = lambda S: 1 + max(c[1] for d in S for c in cells(d))
def read(name):
    for l in open(os.path.join(here, name)): h, A = l.split(':'); yield h.split(), tuple(tuple(map(int, d.split(','))) for d in A.split())
bound = lambda s: None if s == '-' else 1000 + int(s[1:]) if s[0] == '=' else int(s)

def matchings(C):
    if not C: return [frozenset()]
    p = min(C); o = []
    for j in range(3):
        q = tuple(p[m] + (m == j) for m in range(3))
        if q in C: o += [M | {(*p, j)} for M in matchings(C - {p, q})]
    return o
def moves(C):
    """all flips and trits inside the set of cells C, as pairs (before, after)"""
    o = set(); cube = list(product((0, 1), repeat=3))
    for p in C | {tuple(c[m] - e[m] for m in range(3)) for c in C for e in cube}:
        for u, v in ((0, 1), (0, 2), (1, 2)):
            S = frozenset(tuple(p[m] + (m == u)*s + (m == v)*t for m in range(3)) for s in (0, 1) for t in (0, 1))
            if S <= C: A, B = matchings(S); o |= {(A, B), (B, A)}
        for c in product((0, 1), repeat=2):
            a = (0,) + c; b = tuple(1 - t for t in a); S = frozenset(tuple(p[m] + e[m] for m in range(3)) for e in cube if e not in (a, b))
            if S <= C: A, B = [t for t in matchings(S) if len({d[3] for d in t}) == 3]; o |= {(A, B), (B, A)}
    return o
def descent(A, t):
    """least number of moves to a smaller (Y,X) on every floor, or None"""
    s = lambda S, ax: (sum(d[2] for d in S if d[3] == ax), sum(d[3] == ax for d in S))
    def smaller(B):                                                          # the difference is linear in the floor f of the pattern, f >= t+1
        (ya, na), (yb, nb), (xa, ma), (xb, mb) = s(A, 1), s(B, 1), s(A, 0), s(B, 0)
        g = lambda f: (yb - ya + f*(nb - na), xb - xa + f*(mb - ma)); return nb <= na and (nb < na or yb != ya or mb <= ma) and g(t + 1) < (0, 0)
    T = frozenset(A); C = frozenset(c for d in A for c in cells(d)); assert len(C) == 2*len(A) and min(c[2] for c in C) == 0 and max(c[0] for c in C) <= 3
    mv = moves(C); lay = {T}; seen = {T}
    for n in range(1, 7):
        lay = {(S - a) | b for S in lay for a, b in mv if a <= S} - seen; seen |= lay
        if any(map(smaller, lay)): return n
def rules(i, k):
    t0 = time.time(); hist = defaultdict(int); L = [(A, int(h[0])) for h, A in read('width4_rules.txt')][i::k]
    for A, t in L: hist[descent(A, t) or 'NONE'] += 1
    print(f'rules {i}/{k}: {len(L)} rules, moves needed {dict(sorted(hist.items(), key=str))}, {hist["NONE"]} without a descent ({time.time()-t0:.0f}s)', flush=True)

def windows(i, k):
    from pysat.solvers import Glucose4
    a = 4; t0 = time.time(); RL = [(A, int(h[0])) for h, A in read('width4_rules.txt')]; st = [(A, int(t), bound(l), bound(r)) for (t, l, r), A in read('width4_statements.txt')]
    if opt.get('control') == 'five': RL = [q for q in RL if descent(*q) < 6]
    if opt.get('control') == 'weak': j = st.index((((0, 0, 0, 0),), 1, 5, None)); st[j] = (st[j][0], 1, 4, None)
    P = {(norm(S, False), t) for A, t in RL for S in (A, fx(A, a), fy(A), fy(fx(A, a)))}
    P = {(frozenset((x - min(d[0] for d in S), y, z, j) for x, y, z, j in S), t) for S, t in P}
    H = [(q, *h) for q, (A, t, cl, cr) in enumerate(st) for h in {(norm(S, True), t, *c) for S, c in ((A, (cl, cr)), (fx(A, a), (cl, cr)), (fy(A), (cr, cl)), (fy(fx(A, a)), (cr, cl)))}]
    hold = lambda v, l, c: c is None or (l == c - 1000 if c >= 1000 else v - l >= c); todo = defaultdict(list)
    for q, (A, t, cl, cr) in enumerate(st):
        A = norm(A, True); m = nrows(A); dep = 1 - min(d[2] for d in A)
        for L, Q, w in product(range(R + 1), range(R + 1), range(1, K + 2)):
            if min(w, K) < dep: assert w <= K; continue                       # A does not fit below floor w
            cls = [(v, l, r) for v in ([w] if w <= K else range(K + 1, FAR)) for l in ([L] if L < R else range(R, FAR)) for r in ([Q] if Q < R else range(R, FAR)) if v >= t and hold(v, l, cl) and hold(v, r, cr) and l + r + m >= BMIN]
            if cls: todo[L, Q, w, m].append((q, A, cls))
    keys = sorted(todo, key=lambda s: (-(s[0] + s[1] + s[3])*min(s[2], K)*(len(todo[s]) + 40), s))[i::k]; nw = steps = longest = 0; bad = []
    for L, Q, w, m in keys:
        fl = min(w, K); y0, y1 = -L, m - 1 + Q; var = {}; V = lambda d: var.setdefault(d, len(var) + 1); cl = []                                 # floors 1-fl .. 0, the top floor 0 is floor w
        for c in product(range(a), range(y0, y1 + 1), range(1 - fl, 1)):
            o = []
            for j, e in product(range(3), (0, -1)):
                d = tuple(c[n] + e*(n == j) for n in range(3)) + (j,); out = cells(d)[1 + e]
                if not 0 <= out[0] < a or (out[1] < y0 and L < R) or (out[1] > y1 and Q < R) or (out[2] < 1 - fl and w <= K): continue
                o.append(V(d))                                                # also dominoes that leave through an open side, the open bottom or the top (covered from above, or a missing cell)
            cl.append(o); cl += [[-u, -v] for u, v in combinations(o, 2)]
        for S, t in P:
            X, Z = (max(c[n] for d in S for c in cells(d)) for n in (0, 2))
            for dz, dy, dx in product(range(max(1 - fl, t + 1 - w), 1 - Z), range(y0, y1 + 2 - nrows(S)), range(a - X)): cl.append([-V((x + dx, y + dy, z + dz, j)) for x, y, z, j in S])
        some = []
        for q, A, cls in todo[L, Q, w, m]:                                    # g = 'this window has a tiling that breaks statement q', with the hypotheses that may be used there
            g = V(('g', q)); some.append(g); cl += [[-g, V(d)] for d in A]
            for h, S, t, cL, cR in H:
                n = nrows(S)
                for e in range(0, fl + min(d[2] for d in S)):                 # top of the hypothesis on floor w-e
                    if e == 0 and h >= q: continue
                    for dy in range(y0, y1 + 2 - n):
                        if all(v - e >= t and hold(v - e, l + dy, cL) and hold(v - e, r + m - dy - n, cR) for v, l, r in cls): cl.append([-g] + [-V((x, y + dy, z - e, j)) for x, y, z, j in S])
        cl.append(some); nw += len(some)
        with tempfile.TemporaryDirectory() as W, Glucose4(bootstrap_with=cl, with_proof=True) as s:
            if s.solve(): bad.append((L, Q, w, [q for q, A, c in todo[L, Q, w, m] if s.solve(assumptions=[var['g', q]])])); continue
            with open(W + '/f.cnf', 'w') as o: o.write(f'p cnf {len(var)} {len(cl)}\n'); o.writelines(' '.join(map(str, c)) + ' 0\n' for c in cl)
            with open(W + '/f.drup', 'w') as o: o.write('\n'.join(s.get_proof()) + '\n0\n')
            q = subprocess.run([RUP, W + '/f.cnf', W + '/f.drup'], capture_output=True, text=True)
            if q.returncode or not q.stdout.startswith('VERIFIED'): bad.append(('PROOF NOT ACCEPTED', L, Q, w, q.stdout, q.stderr[-200:])); continue
            n = int(q.stdout.split(',')[1].split()[0]); steps += n; longest = max(longest, n)
    print(f'windows {i}/{k}{" control " + opt["control"] if "control" in opt else ""}: {nw} windows in {len(keys)} formulas, {len(bad)} formulas not refuted {bad[:4]}, proofs accepted with {steps} steps, longest {longest} ({time.time()-t0:.0f}s)', flush=True)

if __name__ == '__main__':
    i, k = map(int, arg[1].split('/')) if len(arg) > 1 else (0, 1)
    {'rules': rules, 'windows': windows}[arg[0]](i, k)
