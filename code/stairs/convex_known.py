# Do the convex shapes catch the sets that strips, corners and their unions missed?  Reads lines "MISMATCH tiling False conditions True [...]" from the files given.
# Then: random dependent sets closed up to flats: is every cyclic flat a union of convex shapes?
import sys, ast, re
from itertools import product
from octant import Matroid, layer, draw
worlds = {}; seen = set(); st = {}
def world(l):
    if l not in worlds:
        L = layer(l); M = Matroid(l); c = {}
        for v in product(range(l+1), repeat=3):
            if sum(v) > l: continue
            for a in product(range(l+1), repeat=3):
                if any(x > y for x, y in zip(v, a)) or sum(a) < l: continue
                S = frozenset(u for u in L if all(x <= y <= z for x, y, z in zip(v, u, a)))
                if S and S not in c: c[S] = len(S)-len(M.basis(sorted(S)))
        worlds[l] = M, {S: n for S, n in c.items() if n > 0}
    return worlds[l]
for f in sys.argv[1:]:
    for line in open(f):
        if 'MISMATCH tiling False' not in line: continue
        H = frozenset(ast.literal_eval(line[line.index('['):])); l = sum(min(H))
        if H in seen: continue
        seen.add(H); M, conv = world(l); assert not M.indep(sorted(H)); hit = [S for S, n in conv.items() if len(S)-len(S & H) < n]; st[l, bool(hit)] = st.get((l, bool(hit)), 0)+1
        if not hit:
            un = None; items = sorted(conv.items(), key=lambda q: -len(q[0] & H)/len(q[0]))
            for i, (S, n) in enumerate(items):
                for T, m in items[:i]:
                    U = S | T
                    if S & T and len(U-H) <= n+m-1 and len(U-H) < len(U)-len(M.basis(sorted(U))): un = len(S), len(T); break
                if un: break
            st[l, 'caught by a union of two', bool(un)] = st.get((l, 'caught by a union of two', bool(un)), 0)+1
            if un: continue
            I = []; C = None
            for x in sorted(H):
                C = M.circuit(I, x)
                if C: break
                I.append(x)
            print('not caught by a convex shape: l', l, 'H, and a circuit in it'); print('\n'.join(a.ljust(2*l+6)+b for a, b in zip(draw(H, l), draw(C, l))), flush=True)
print(st)
