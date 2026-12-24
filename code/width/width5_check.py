"""Checks for WIDTH5.md.  A domino x,y,z,i has its lowest cell at (x,y,z) and points in direction i (0 = x, 1 = y, 2 = z).  Needs python-sat.
  width5_check.py exchanges                every line A > C of width5_exchanges.txt: flips and trits inside the cells of A lead from A to C, and C is cheaper.  Exact fractions.
  width5_check.py boxes a b h [f,f,..]     the two hypotheses of the cut lemma for depth h: the closed boxes a x b x f for f = 2, 4, .., h-2, and the top h floors of a taller box.
                                           Glucose refutes each formula and writes a proof, and ../compression/rup checks the proof.  The last argument selects some of these f.
  weak=1                                   control: only every fourth exchange.
  rup=path                                 the proof checker, if it is not ../compression/rup/target/debug/rup"""
import sys, os, subprocess, tempfile, time
from fractions import Fraction as F
from itertools import product
here = os.path.dirname(os.path.abspath(__file__)); opt = dict(a.split('=', 1) for a in sys.argv[1:] if '=' in a); arg = [a for a in sys.argv[1:] if '=' not in a]
RUP = opt.get('rup') or os.path.join(here, '../compression/rup/target/debug/rup' + ('.exe' if os.name == 'nt' else ''))
UNIT = ((1, 0, 0), (0, 1, 0), (0, 0, 1)); side = lambda s: tuple(tuple(map(int, d.split(','))) for d in s.split())
LIST = [tuple(map(side, l.split('>'))) for l in open(os.path.join(here, 'width5_exchanges.txt'))]
edge = lambda d: frozenset((d[:3], tuple(d[k] + UNIT[d[3]][k] for k in range(3))))

def cost(D): return sum(((F(1), F(63, 10))[i] * F(3)**x * F(5)**z for x, y, z, i in D if i < 2), F(0))

def moves(M):
    """all tilings of the same cells that are one flip or one trit away; M is a set of edges"""
    mate = {}
    for e in M: p, q = tuple(e); mate[p] = q; mate[q] = p
    for p in mate:
        for i, j in ((0, 1), (0, 2), (1, 2), (1, 0), (2, 0), (2, 1)):
            q, r = (tuple(p[k] + UNIT[m][k] for k in range(3)) for m in (i, j)); s = tuple(q[k] + UNIT[j][k] for k in range(3))
            if mate[p] == q and mate.get(r) == s: yield M - {frozenset((p, q)), frozenset((r, s))} | {frozenset((p, r)), frozenset((q, s))}
    for b in {tuple(p[k] - o[k] for k in range(3)) for p in mate for o in product((0, 1), repeat=3)}:
        for f in ((0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)):                  # a unit cube without two opposite corners is a hexagon
            h = [tuple(b[k] + (v[k] ^ f[k]) for k in range(3)) for v in ((1, 0, 0), (1, 1, 0), (0, 1, 0), (0, 1, 1), (0, 0, 1), (1, 0, 1))]
            X, Y = ({frozenset((h[i], h[(i + 1) % 6])) for i in s} for s in ((0, 2, 4), (1, 3, 5)))
            for P, Q in ((X, Y), (Y, X)):
                if P <= M: yield M - P | Q

def exchanges():
    longest = 0
    for A, C in LIST:
        a, c = frozenset(map(edge, A)), frozenset(map(edge, C)); U = {p for e in a for p in e}
        assert len(U) == 2*len(A) == 2*len(C) and U == {p for e in c for p in e} and cost(C) < cost(A)
        dist = {a: 0}; todo = [a]
        for M in todo:
            for N in moves(M):
                if N not in dist: dist[N] = dist[M] + 1; todo.append(N)
        longest = max(longest, dist[c])
    print(f'{len(LIST)} exchanges: flips and trits inside their own cells (at most {longest}), each lowers the cost')

def boxes(a, b, h, only):
    """floors t = 0 .. f-1 are counted from the top; one variable per cell and neighbour: 'my partner is that neighbour'"""
    from pysat.solvers import Glucose4
    N6 = {'E': (1, 0, 0), 'W': (-1, 0, 0), 'N': (0, 1, 0), 'S': (0, -1, 0), 'U': (0, 0, -1), 'D': (0, 0, 1)}; OPP = dict(zip('EWNSUD', 'WESNDU')); ok = True
    for f in range(2, h + 1, 2):
        if only and f not in only: continue
        closed = f < h; t0 = time.time(); inside = lambda c: 0 <= c[0] < a and 0 <= c[1] < b and 0 <= c[2] < f; v = {}; cl = []
        cells = [(x, y, t) for t in range(f) for y in range(b) for x in range(a)]; step = lambda c, k: tuple(c[i] + N6[k][i] for i in range(3))
        for c in cells:
            for k in N6:
                if inside(step(c, k)) or (k == 'D' and not closed and c[2] == f - 1): v[c, k] = len(v) + 1
        for c in cells:
            o = [v[c, k] for k in N6 if (c, k) in v]; cl.append(o); cl += [[-o[i], -o[j]] for i in range(len(o)) for j in range(i)]
            for k in 'END':
                if inside(step(c, k)): p, r = v[c, k], v[step(c, k), OPP[k]]; cl += [[-p, r], [p, -r]]
        cl.append([v[c, k] for c in cells if c[2] == 0 for k in 'EN' if (c, k) in v])                                          # a horizontal domino on the top floor
        seen = set()
        for A, _ in LIST[::4] if 'weak' in opt else LIST:
            top = max(z + (i == 2) for x, y, z, i in A); D = [(x, y, top - z - (i == 2), 'END'[i]) for x, y, z, i in A]; lo = [min(e[i] for e in D) for i in range(3)]
            for X, Y, T in product(range(a), range(b), range(f)):
                c = [v.get(((X + x - lo[0], Y + y - lo[1], T + t - lo[2]), k)) for x, y, t, k in D]
                if None not in c: seen.add(tuple(sorted(-q for q in c)))
        cl += map(list, sorted(seen)); name = f'{a}x{b}, {f} floors, {"closed" if closed else "open below"}'
        with tempfile.TemporaryDirectory() as W, Glucose4(bootstrap_with=cl, with_proof=True) as s:
            if s.solve(): print(f'{name}: A STUCK STATE EXISTS ({time.time()-t0:.0f}s)', flush=True); ok = False; continue
            P = s.get_proof(); n = len(cl)
            with open(W + '/f.cnf', 'w') as o: o.write(f'p cnf {len(v)} {n}\n'); o.writelines(' '.join(map(str, c)) + ' 0\n' for c in cl)
            with open(W + '/f.drup', 'w') as o: o.writelines(p + '\n' for p in P); o.write('0\n')
            s.delete(); del P, cl, seen, v                                     # the proof checker needs the memory
            q = subprocess.run([RUP, W + '/f.cnf', W + '/f.drup'], capture_output=True, text=True); good = q.returncode == 0 and q.stdout.startswith('VERIFIED'); ok &= good
            print(f'{name}: no stuck state, proof {q.stdout.strip() or "NOT CHECKED " + q.stderr[-200:]} ({time.time()-t0:.0f}s)', flush=True)
    print(f'{a}x{b}, depth {h}' + (f', only f = {only}' if only else '') + ':', 'all refuted, all proofs accepted' if ok else 'NOT PROVED', flush=True)

if arg[0] == 'exchanges': exchanges()
if arg[0] == 'boxes': boxes(*map(int, arg[1:4]), list(map(int, arg[4].split(','))) if len(arg) > 4 else None)
