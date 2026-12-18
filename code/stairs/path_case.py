# Exchange Claim (X), case 2 of Proposition 3: pairs of states M1, M2 of (t, C) that differ by one path l0,c1,l1,...,cn,ln, n >= 2, such that H0 + l_i has no tiling above for 0 < i < n.
# m_i = third neighbor of c_i in layer t-1.  For each pair: is it settled by
#   chord : some m_i is an l_j (not c1-ln, cn-l0)      split : 2 <= i <= n-1, m_i free (in H0), H0 - m_i + l0 + ln a basis    (both proved to shorten the path)
#   ends  : n = 2 and one of the two 3-step routes over m_1 or m_2 exists
# The others ("rest") are listed with the length of a shortest way by single changes and hexagon turns.     usage: python path_case.py t all | seconds [seed] [show]
import sys, random, time
from itertools import combinations
from collections import Counter, deque
from octant import layer, up, down, draw
from recursion import M as Mt
minus = lambda u, m: tuple(v-(n == m) for n, v in enumerate(u))
class Layer:
    def __init__(s, t):
        s.t = t; s.L = layer(t-1); s.T = layer(t); s.ix = {u: 1 << i for i, u in enumerate(s.L)}; s.all = (1 << len(s.L))-1; s.m = Mt(t-1); s.need = len(s.L)-s.m.full; s.known = {}
    def basis(s, h):
        if h not in s.known: S = [u for u in s.L if h & s.ix[u]]; s.known[h] = len(S) == s.m.full and s.m.rank(S) == len(S)
        return s.known[h]
    def states(s, C, cap=10**9):
        st = [((), 0)]
        for c in C:
            st = [(M+(m,), F | b) for M, F in st for m in range(3) if c[m] for b in [s.ix[minus(c, m)]] if not F & b]
            if len(st) > cap: return None
        return {M: F for M, F in st if s.basis(s.all & ~F)}
    def steps(s, C, M, good):
        for n, m in enumerate(M):
            for k in range(3):
                if k != m:
                    N = M[:n]+(k,)+M[n+1:]
                    if N in good: yield N
        pos = {c: n for n, c in enumerate(C)}
        for c in C:
            q = (c[0]+1, c[1], c[2])
            if q[1] and q[2]:
                tr = [pos.get(minus(q, m)) for m in range(3)]
                if None not in tr:
                    for a in (1, 2):
                        if all(M[tr[m]] == (m+a) % 3 for m in range(3)):
                            N = list(M)
                            for m in range(3): N[tr[m]] = (m-a) % 3
                            if tuple(N) in good: yield tuple(N)
def path_of(C, M1, M2):
    """the path (l, c) if M1 and M2 differ by one path, else None"""
    D = [i for i in range(len(C)) if M1[i] != M2[i]]; fr = {minus(C[i], M1[i]): i for i in D}; to = {minus(C[i], M2[i]) for i in D}; st = [l for l in fr if l not in to]
    if len(st) != 1: return None
    l = [st[0]]; c = []
    while l[-1] in fr: i = fr[l[-1]]; c.append(i); l.append(minus(C[i], M2[i]))
    return (l, c) if len(c) == len(D) else None
def third(C, i, M1, M2): k = 3-M1[i]-M2[i]; return minus(C[i], k) if C[i][k] else None
def classify(W, C, M1, M2, F1, l, c):
    n = len(c); H = W.all & ~F1; ix = W.ix; H0 = H & ~ix[l[-1]]
    if any(W.basis(H0 | ix[x]) for x in l[1:-1]): return 'reducible'
    m = [third(C, i, M1, M2) for i in c]
    for i in range(n):
        if m[i] in l:
            j = l.index(m[i])
            if (i, j) not in ((0, n), (n-1, 0)): return 'chord'
    for i in range(1, n-1):
        if m[i] and H0 & ix[m[i]] and W.basis(H0 & ~ix[m[i]] | ix[l[0]] | ix[l[-1]]): return 'split'
    if n == 2:
        a, b = m
        for x, y in ((a, l[0]), (b, l[2])):
            if x and H0 & ix[x] and W.basis(H0 & ~ix[x] | ix[l[0]] | ix[l[2]]) and W.basis(H0 & ~ix[x] | ix[l[1]] | ix[y]): return 'ends'
    return 'rest'
def dist(W, C, M1, M2, good):
    prev = {M1: None}; q = deque([M1])
    while q:
        x = q.popleft()
        if x == M2:
            way = [x]
            while prev[way[-1]]: way.append(prev[way[-1]])
            return way[::-1]
        for y in W.steps(C, x, good):
            if y not in prev: prev[y] = x; q.append(y)
    return None
if __name__ == '__main__':
    t, mode = int(sys.argv[1]), sys.argv[2]; rnd = random.Random(int(sys.argv[3]) if len(sys.argv) > 3 else 1); nshow = int(sys.argv[4]) if len(sys.argv) > 4 else 2; W = Layer(t); t0 = time.time(); st = Counter(); seen = 0; hard = Counter(); shown = Counter()
    def sets():
        if mode == 'all': yield from combinations(W.T, W.need)
        else:
            while time.time()-t0 < float(mode):
                w = [rnd.choice((0, 0, 1, 2, 3, -1, -2)) for _ in range(3)]; nz = rnd.choice((.01, .5, 2, 6, 50)); yield tuple(sorted(sorted(W.T, key=lambda u: sum(x*y for x, y in zip(w, u))+rnd.random()*nz)[:W.need]))
    for C in sets():
        good = W.states(C, 60000)
        if not good: continue
        st['sets C'] += 1; G = list(good); pairs = combinations(G, 2) if len(G) < 400 else ((rnd.choice(G), rnd.choice(G)) for _ in range(40000))
        for M1, M2 in pairs:
            F1, F2 = good[M1], good[M2]; d = F1 ^ F2
            if not d or bin(d).count('1') != 2: continue
            p = path_of(C, M1, M2)
            if not p or len(p[1]) < 2: continue
            k = classify(W, C, M1, M2, F1, *p); st[k] += 1
            if k == 'reducible': continue
            n = len(p[1]); st[k, n] += 1
            if k == 'rest':
                way = dist(W, C, M1, M2, good); others = set().union(*({i for i in range(len(C)) if a[i] != b[i]} for a, b in zip(way, way[1:])))-set(p[1]); key = (n, len(way)-1, len(others)); hard[key] += 1
                if shown[n] < nshow:
                    shown[n] += 1; l, c = p; print('t', t, 'n', n, 'steps', len(way)-1, 'other cells moved', len(others)); Fset = {u for u in W.L if F1 & W.ix[u]}
                    a = draw(set(C), t); b = [' '*(t-1-r)+' '.join(str(l.index(u)) if u in l else 'h' if u not in Fset else 'x' if W.basis(W.all & ~F1 & ~W.ix[l[-1]] | W.ix[u]) else '.' for u in [(t-1-r, q, r-q) for q in range(r+1)]) for r in range(t)]+['']
                    for r in range(t+1): print(a[r].ljust(2*t+6), b[r])
                    print('path l', l, 'c', [C[i] for i in c], 'm', [third(C, i, M1, M2) for i in c], flush=True)
    print('t', t, dict(sorted(st.items(), key=str)), '\n   rest: (n, shortest way, other cells moved)', dict(sorted(hard.items())), f'{time.time()-t0:.0f}s', flush=True)
