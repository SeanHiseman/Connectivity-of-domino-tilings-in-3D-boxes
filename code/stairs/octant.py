# Far-corner coordinates: u = far - x, layer l = {u >= 0 : |u| = l} is a triangle of side l+1.  Pyramid above layer l: all layers < l.
# Matroid M_l on layer l: P is independent if P and all blacks of the pyramid (layers l-2, l-4, ...) can be matched into the whites (layers l-1, l-3, ...).
# Bases = the sets P for which P + pyramid has a tiling; rank = floor((l+1)^2/4).   usage: python octant.py l [show]    lists the circuits up to symmetry
import sys
from itertools import combinations, permutations
from collections import Counter
def layer(l): return [(a, b, l-a-b) for a in range(l+1) for b in range(l+1-a)]
def up(u): return [tuple(u[n]-(n == m) for n in range(3)) for m in range(3) if u[m]]
def down(u): return [tuple(u[n]+(n == m) for n in range(3)) for m in range(3)]
class Matroid:
    def __init__(self, l):
        self.l = l; self.mate = {}  # white -> black, blacks of the pyramid matched first
        for k in range(l-2, -1, -2):
            for x in layer(k): assert self.aug(x, self.mate)
        self.rank_full = len(self.basis(layer(l)))
    def nb(self, x): return up(x)+([y for y in down(x)] if sum(x) < self.l else [])
    def aug(self, x, mate, seen=None):
        seen = set() if seen is None else seen
        for w in self.nb(x):
            if w not in seen:
                seen.add(w)
                if w not in mate or self.aug(mate[w], mate, seen): mate[w] = x; return True
        return False
    def basis(self, S):
        mate = dict(self.mate); return [x for x in S if self.aug(x, mate)]
    def indep(self, S): return len(self.basis(S)) == len(S)
    def circuit(self, I, x):
        """the circuit in I + x, or None if I + x is independent; I independent"""
        mate = dict(self.mate)
        for y in I: assert self.aug(y, mate)
        seen = set()
        if self.aug(x, mate, seen): return None
        return frozenset([x]+[mate[w] for w in seen if sum(mate[w]) == self.l])
def draw(S, l):
    rows = []
    for a in range(l+1): rows.append(' '*(l-a)+' '.join('O' if (l-a, b, a-b) in S else '.' for b in range(a+1)))
    return rows
if __name__ == '__main__':
    l = int(sys.argv[1]); M = Matroid(l); L = layer(l); print('layer', l, 'points', len(L), 'rank', M.rank_full, (l+1)**2//4); circ = set()
    for k in range(2, M.rank_full+2):
        for S in combinations(L, k):
            s = frozenset(S)
            if any(c <= s for c in circ): continue
            if not M.indep(S): circ.add(s)
        print(' circuits with', k, 'points:', sum(len(c) == k for c in circ), flush=True)
    orb = {min(tuple(sorted(tuple(u[p[n]] for n in range(3)) for u in c)) for p in permutations(range(3))) for c in circ}; print('up to symmetry', Counter(len(o) for o in orb))
    show = int(sys.argv[2]) if len(sys.argv) > 2 else 40; pics = [draw(set(o), l) for o in sorted(orb, key=lambda o: (len(o), o))[:show]]
    for i in range(0, len(pics), 8):
        for r in range(l+1): print('   '.join(p[r].ljust(2*l+1) for p in pics[i:i+8]))
        print()
