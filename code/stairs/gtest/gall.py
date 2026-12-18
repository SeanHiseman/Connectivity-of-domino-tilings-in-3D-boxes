"""Exact test of the weaker hypothesis G(t,C,W) for ALL exteriors W at once.

Standalone (standard library only, no project imports).  Definitions follow
PATHS.md, section "Allowing a single exterior domino".

  R      = all box cells of level < t, plus C (a subset of level t).
  state  = partners of the cells of C, with the rest of R tileable.
  link   = a single flip or trit in some tiling of R that changes the record.
  R'     = R + {r, y} for a missing cell r of level t and y = W(r) (level t+1).
  G      = ordinary links, plus M ~ N when M+(r,y) and N+(r,y) are in one
           component of the record graph of R'.

For every non-roof pair (r,y) we compute exactly which ordinary components
the record graph of R' joins.  A pair is a roof if y has no neighbour in C;
then y can only pair with r inside R' and the pair adds nothing.  G(t,C,W) is
disconnected for some W  iff  for some split of the ordinary components the
complement of R minus all pairs that join across the split has a perfect
matching (each missing cell must pair upwards, since all lower levels are in R).
"""
from itertools import product
import sys
import time


def nbrs(x):
    i, j, k = x
    return ((i-1, j, k), (i+1, j, k), (i, j-1, k), (i, j+1, k), (i, j, k-1), (i, j, k+1))


def lvl(x):
    return x[0]+x[1]+x[2]


def cube_hexagon(c):
    cols = list(zip(*c))
    return all(sum(col)-6*min(col) == 3 for col in cols)


def supports(p, universe):
    """All alternating 4- and 6-cycles through p inside a unit cube (flips, trits)."""
    out = []
    def extend(path):
        if len(path) in (4, 6) and p in nbrs(path[-1]):
            if path[1] < path[-1]:
                if len(path) == 4 or cube_hexagon(path):
                    out.append(tuple(path))
        if len(path) < 6:
            for y in nbrs(path[-1]):
                if y in universe and y not in path and all(max(a)-min(a) <= 1 for a in zip(*path, y)):
                    extend(path+[y])
    extend([p])
    res = []
    for c in out:
        n = len(c)
        A = [(c[2*i], c[2*i+1]) for i in range(n//2)]
        B = [(c[2*i+1], c[(2*i+2) % n]) for i in range(n//2)]
        res.append((A, B))
        res.append((B, A))
    return res


class Lower:
    """Matching oracle on a fixed universe of cells with warm starts."""

    def __init__(self, cells):
        self.cells = set(cells)
        self.adj = {x: [y for y in nbrs(x) if y in self.cells] for x in self.cells}
        self.calls = 0

    def complete(self, alive, warm=None, forbid=None):
        """Perfect matching of `alive` (a set), or None.  forbid: set of frozenset edges."""
        self.calls += 1
        even = [x for x in alive if lvl(x) % 2 == 0]
        if 2*len(even) != len(alive):
            return None
        mate = {}
        if warm:
            for x in even:
                y = warm.get(x)
                if y is not None and y in alive and (forbid is None or frozenset((x, y)) not in forbid):
                    mate[x] = y
                    mate[y] = x
        adj = self.adj
        for root in even:
            if root in mate:
                continue
            # greedy first
            done = False
            for v in adj[root]:
                if v in alive and v not in mate and (forbid is None or frozenset((root, v)) not in forbid):
                    mate[root] = v
                    mate[v] = root
                    done = True
                    break
            if done:
                continue
            parent = {}
            queue = [root]
            found = None
            for u in queue:
                for v in adj[u]:
                    if v not in alive or v in parent:
                        continue
                    if forbid is not None and frozenset((u, v)) in forbid:
                        continue
                    if mate.get(u) == v:
                        continue
                    parent[v] = u
                    if v not in mate:
                        found = v
                        break
                    queue.append(mate[v])
                if found is not None:
                    break
            if found is None:
                return None
            v = found
            while True:
                u = parent[v]
                old = mate.get(u)
                mate[v] = u
                mate[u] = v
                if u == root:
                    break
                v = old
        return mate


class Layer:
    """States and links of a region R' = lower levels + top cells T."""

    def __init__(self, box, t, top, oracle):
        self.box = box
        self.t = t
        self.top = sorted(top)
        self.T = set(top)
        self.lower = oracle
        self.low = {x for x in box if lvl(x) < t}
        self.universe = self.low | self.T
        self.moves = {c: supports(c, self.universe) for c in self.top}

    def used(self, rec):
        return {v for c, v in rec.items() if v not in self.T}

    def enumerate(self):
        """All records (dict top cell -> partner) with a tileable rest."""
        T = self.T
        opts = {c: [v for v in nbrs(c) if v in self.universe] for c in self.top}
        out = []
        base = self.low | T

        def visit(alive, left, rec, warm):
            if not left:
                out.append((dict(rec), warm))
                return
            best = None
            for c in left:
                o = [v for v in opts[c] if v in alive]
                if best is None or len(o) < len(best[1]):
                    best = (c, o)
                    if len(o) <= 1:
                        break
            c, o = best
            for v in o:
                rest = alive - {c, v}
                m = self.lower.complete(rest, warm)
                if m is None:
                    continue
                rec[c] = v
                if v in T:
                    rec[v] = c
                    nl = left - {c, v}
                else:
                    nl = left - {c}
                visit(rest, nl, rec, m)
                del rec[c]
                if v in T:
                    del rec[v]
        visit(base, set(self.top), {}, None)
        return out

    def key(self, rec):
        return tuple(rec[c] for c in self.top)

    def neighbours(self, rec, warm, through=None):
        """Yield (new record, new lower tiling) for every link from rec."""
        T = self.T
        used = self.used(rec)
        cells = self.top if through is None else through
        seen = set()
        for c in cells:
            for old, new in self.moves[c]:
                ok = True
                extras = []
                for a, b in old:
                    ta, tb = a in T, b in T
                    if ta or tb:
                        if (ta and rec[a] != b) or (tb and rec[b] != a):
                            ok = False
                            break
                    else:
                        if a in used or b in used:
                            ok = False
                            break
                        extras.append((a, b))
                if not ok:
                    continue
                after = dict(rec)
                for a, b in new:
                    if a in T:
                        after[a] = b
                    if b in T:
                        after[b] = a
                k = self.key(after)
                if k in seen:
                    continue
                alive = self.low - used
                for a, b in extras:
                    alive = alive - {a, b}
                m = self.lower.complete(alive, warm)
                if m is None:
                    continue
                seen.add(k)
                nm = dict(m)
                for a, b in new:
                    if a not in T and b not in T:
                        nm[a] = b
                        nm[b] = a
                yield after, nm


class UF:
    def __init__(self):
        self.p = {}

    def find(self, x):
        p = self.p
        p.setdefault(x, x)
        while p[x] != x:
            p[x] = p[p[x]]
            x = p[x]
        return x

    def union(self, a, b):
        a, b = self.find(a), self.find(b)
        if a != b:
            self.p[a] = b


def ordinary(box, t, C, oracle, log=print):
    lay = Layer(box, t, C, oracle)
    recs = lay.enumerate()
    keys = {lay.key(r): i for i, (r, w) in enumerate(recs)}
    uf = UF()
    for i, (rec, warm) in enumerate(recs):
        uf.find(i)
        for after, nm in lay.neighbours(rec, warm):
            j = keys.get(lay.key(after))
            assert j is not None, 'link to an unlisted state'
            uf.union(i, j)
    comp = [uf.find(i) for i in range(len(recs))]
    labels = {c: n for n, c in enumerate(sorted(set(comp), key=lambda c: -comp.count(c)))}
    comp = [labels[c] for c in comp]
    return lay, recs, comp


def excursion(box, t, C, r, y, oracle, recs, comp, limit=200000):
    """Partition of ordinary components induced by the record graph of R+{r,y}."""
    top = set(C) | {r, y}
    lay = Layer(box, t, top, oracle)
    uf = UF()
    ncomp = max(comp)+1
    for c in range(ncomp):
        uf.find(('c', c))
    frontier = []
    seen = {}
    # Extensions of the ordinary states: only moves through y can leave F_r.
    for i, (rec, warm) in enumerate(recs):
        ext = dict(rec)
        ext[r] = y
        ext[y] = r
        k = lay.key(ext)
        seen[k] = ('c', comp[i])
        for after, nm in lay.neighbours(ext, warm, through=[y]):
            if after[y] == r:
                continue  # an ordinary move cannot go through y; defensive
            k2 = lay.key(after)
            if k2 not in seen:
                seen[k2] = k2
                frontier.append((after, nm))
            uf.union(('c', comp[i]), seen[k2])
    count = 0
    while frontier:
        rec, warm = frontier.pop()
        k = lay.key(rec)
        count += 1
        if count > limit:
            raise RuntimeError('excursion search limit')
        for after, nm in lay.neighbours(rec, warm):
            k2 = lay.key(after)
            if after[y] == r:
                # back in F_r: identify with the ordinary state
                node = seen.get(k2)
                assert node is not None and node[0] == 'c', 'unknown ordinary state reached'
                uf.union(seen[k], node)
                continue
            if k2 not in seen:
                seen[k2] = k2
                frontier.append((after, nm))
            uf.union(seen[k], seen[k2])
    groups = {}
    for c in range(ncomp):
        groups.setdefault(uf.find(('c', c)), []).append(c)
    return sorted(groups.values()), count


def roof(C, r, y):
    return not any(x in C for x in nbrs(y) if lvl(x) == lvl(r) and x != r)


def run(box, t, C, name='', limit=200000, log=print):
    t0 = time.time()
    R = {x for x in box if lvl(x) < t} | set(C)
    lower_cells = {x for x in box if lvl(x) <= t+1}
    oracle = Lower(lower_cells)
    if oracle.complete(R) is None:
        log(f'{name}: R(t,C) has no tiling')
        return None
    K = box - R
    Kor = Lower(K)
    if Kor.complete(K) is None:
        log(f'{name}: the complement has no tiling')
        return None
    lay, recs, comp = ordinary(box, t, C, oracle)
    ncomp = max(comp)+1
    sizes = [comp.count(c) for c in range(ncomp)]
    log(f'{name}: |R|={len(R)} |C|={len(C)} states={len(recs)} components={sizes} ({time.time()-t0:.0f}s)')
    if ncomp == 1:
        return {'components': sizes, 'G_fails': False}
    L = {x for x in box if lvl(x) == t}
    missing = sorted(L - set(C))
    pairs = {}
    nroof = 0
    for r in missing:
        for m in range(3):
            y = tuple(v+(d == m) for d, v in enumerate(r))
            if y not in box:
                continue
            if roof(C, r, y):
                nroof += 1
                continue
            groups, cnt = excursion(box, t, C, r, y, oracle, recs, comp, limit)
            pairs[(r, y)] = groups
            joined = [g for g in groups if len(g) > 1]
            log(f'  pair {r}->{y}: records explored {cnt}, joins {joined}')
    log(f'  roof pairs {nroof}, non-roof pairs {len(pairs)} ({time.time()-t0:.0f}s)')
    # every split of the components into two nonempty sides
    result = {'components': sizes, 'G_fails': False, 'pairs': pairs}
    for mask in range(1, 2**(ncomp-1)):
        side = {c for c in range(ncomp) if mask >> c & 1}
        forbid = set()
        for (r, y), groups in pairs.items():
            for g in groups:
                if any(c in side for c in g) and any(c not in side for c in g):
                    forbid.add(frozenset((r, y)))
                    break
        m = Kor.complete(K, forbid=forbid)
        log(f'  split {sorted(side)} | rest: crossing pairs {len(forbid)}, exterior avoiding them: {"YES" if m else "no"}')
        if m:
            result['G_fails'] = True
            result.setdefault('witness', []).append((sorted(side), m))
    log(f'{name}: G fails for some W: {result["G_fails"]} ({time.time()-t0:.0f}s)')
    return result
