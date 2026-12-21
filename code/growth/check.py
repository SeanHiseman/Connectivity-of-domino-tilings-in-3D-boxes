"""Second program for notes/GROWTH.md. Standard library only. Works on cells, dominoes and unit cubes
and shares no code with the other programs; `compare` imports them only to compare answers.

usage: python -B check.py rule                    the windows on which the rule fails
       python -B check.py variants                the windows that refute the other growth statements
       python -B check.py compare AxB stride      depths of growth.py and answers of rule.py

A window is drawn floor by floor, 0 to 3 from left to right: <> and ^v are horizontal dominoes,
u below d is a vertical one, o is a hole.
"""
import json
import sys
from collections import Counter, deque
from itertools import combinations, product
from pathlib import Path


class Window:
    """All dominoes and moves over an a x b base with four floors. A tiling is a bit mask."""

    def __init__(self, a, b):
        self.a, self.b = a, b
        cells = list(product(range(a), range(b), range(4)))
        inside = set(cells)
        self.dom = {}
        for c in cells:
            for i in range(3):
                d = tuple(v+(i == j) for j, v in enumerate(c))
                if d in inside:
                    self.dom[frozenset((c, d))] = len(self.dom)
        self.kind = [max(d)[2]-min(d)[2] and min(d)[2]+1 for d in self.dom]    # 0 or 1 + lower floor
        self.cross = sum(1 << k for k, z in enumerate(self.kind) if z == 2)
        self.jewel = sum(1 << k for k, z in enumerate(self.kind) if z in (1, 3))
        self.moves = []             # (old, new, cells) in both directions
        unit = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
        add = lambda p, *vs: tuple(map(sum, zip(p, *vs)))
        for c in cells:
            for u, v in combinations(unit, 2):
                self.ring([c, add(c, u), add(c, u, v), add(c, v)], inside)
            cube = [add(c, e) for e in product((0, 1), repeat=3)]
            for e in product((0, 1), repeat=2):
                skip = {add(c, (0, *e)), add(c, (1, 1-e[0], 1-e[1]))}
                left = [p for p in cube if p not in skip]
                path = [left[0]]
                while len(path) < 6:
                    path.append(next(p for p in left if p not in path and
                                     sum(abs(x-y) for x, y in zip(p, path[-1])) == 1))
                self.ring(path, inside)
        self.sites = list(product(range(a), range(b)))

    def ring(self, path, inside):
        if set(path) <= inside:
            n = len(path)
            m = [sum(1 << self.dom[frozenset((path[i], path[(i+1) % n]))] for i in range(s, n, 2)) for s in (0, 1)]
            self.moves += [(m[0], m[1], path), (m[1], m[0], path)]

    def keep(self):
        """Moves that keep the number of crossings, split into planar flips and the others."""
        plan, other = [], []
        for x, y, c in self.moves:
            if (x & self.cross).bit_count() == (y & self.cross).bit_count():
                (plan if len({p[2] for p in c}) == 1 else other).append((x, x ^ y, c))
        return plan, other

    def read(self, text):
        t, used = 0, set()
        rows = [r.split() for r in text.strip().split('\n')]
        at = {(x, y, z): rows[y][z][x] for y in range(self.b) for z in range(4) for x in range(self.a)}
        for (x, y, z), s in at.items():
            if s in '<^u':
                q = {'<': (x+1, y, z), '^': (x, y+1, z), 'u': (x, y, z+1)}[s]
                assert at[q] == {'<': '>', '^': 'v', 'u': 'd'}[s] and not {(x, y, z), q} & used
                used |= {(x, y, z), q}
                t |= 1 << self.dom[frozenset(((x, y, z), q))]
        assert all((s == 'o') == (c not in used) and (s != 'o' or c[2] in (0, 3)) for c, s in at.items())
        return t

    def excess(self, t):
        """e/2, from the definition e = 2D - holes."""
        e = 2*(t & self.cross).bit_count()-(4*self.a*self.b-2*t.bit_count())
        assert e % 2 == 0
        return e//2

    def has(self, t, p, q):
        k = self.dom.get(frozenset((p, q)))
        return k is not None and t >> k & 1

    def offered(self, t, p, q):
        """Edge pq available in both slabs."""
        return all(self.has(t, (*p, i), (*q, i)) or
                   self.has(t, (*p, i), (*p, o)) and self.has(t, (*q, i), (*q, o)) for i, o in ((1, 0), (2, 3)))

    def search(self, t):
        """(Xb, Xw), or None if an alternating cancellation exists."""
        M = {s for s in self.sites if self.has(t, (*s, 1), (*s, 2))}
        out = []
        for colour in (0, 1):
            X = {s for s in M if sum(s) % 2 == colour}
            todo = deque(X)
            while todo:
                x, y = p = todo.popleft()
                for q in ((x+1, y), (x-1, y), (x, y+1), (x, y-1)):
                    if q in X or not (0 <= q[0] < self.a and 0 <= q[1] < self.b):
                        continue
                    if sum(p) % 2 == colour or self.offered(t, p, q):
                        if q in M:
                            return None
                        X.add(q)
                        todo.append(q)
            out.append(frozenset(X))
        return tuple(out)

    def closure(self, start, flips):
        seen = {start}
        todo = deque(seen)
        while todo:
            u = todo.popleft()
            for x, f, _ in flips:
                if u & x == x and u ^ f not in seen:
                    seen.add(u ^ f)
                    todo.append(u ^ f)
        return seen


class Rule:
    """The rule of the note, read literally: no list of patterns, every supply found by search."""

    def __init__(self, W):
        self.W = W
        plan, other = W.keep()
        self.hops = [m for m in other if m[0] & W.cross]
        self.pair = [m for m in other if not m[0] & W.cross]
        self.free = plan+self.hops
        self.memo = {}

    def plain_arcs(self, t):
        """(inner floor, base path) of every arc from crossing to crossing in one pair."""
        W = self.W
        part = {}
        for d, k in W.dom.items():
            if t >> k & 1:
                p, q = d
                part[p], part[q] = q, p
        ends = [s for s in W.sites if W.has(t, (*s, 1), (*s, 2))]
        for inner, outer in ((1, 0), (2, 3)):
            for s in ends:
                path, z = [s], outer
                while (q := part.get((*path[-1], z))) is not None:
                    assert q[2] == z
                    path.append(q[:2])
                    if q[:2] in ends:
                        if s < path[-1]:
                            yield inner, path
                        break
                    z = inner+outer-z

    def supplies(self, t, p, q, inner):
        """Minimal sets of dominoes of the 2x3 patch around pq, in the pair with this inner floor, that
        moves inside their own cells turn into a set with pq on the inner floor."""
        W = self.W
        outer = 3*inner-3
        d = (q[0]-p[0], q[1]-p[1])
        patch = {(s[0]+i*d[1], s[1]+i*d[0], z) for s in (p, q) for i in (-1, 0, 1) for z in (inner, outer)}
        here = [k for e, k in W.dom.items() if e <= patch and t >> k & 1]
        local = [m for m in self.moves_in(patch)]
        want = 1 << W.dom[frozenset(((*p, inner), (*q, inner)))]
        good = []
        for n in range(1, len(here)+1):
            for S in combinations(here, n):
                m = sum(1 << k for k in S)
                if not any(g & m == g for g in good) and any(u & want for u in W.closure(m, local)):
                    good.append(m)
        return good

    def moves_in(self, patch):
        key = frozenset(patch)
        if key not in self.memo:
            self.memo[key] = [(x, x ^ y, c) for x, y, c in self.W.moves if set(c) <= key]
        return self.memo[key]

    def exit(self, t):
        if self.W.search(t) is None:
            return True
        for inner, path in self.plain_arcs(t):
            lists = [self.supplies(t, p, q, 3-inner) for p, q in zip(path[1::2], path[2::2])]
            def pick(i, used):
                return i == len(lists) or any(pick(i+1, used | m) for m in lists[i] if not m & used)
            if pick(0, 0):
                return True
        return False

    def stage(self, t):
        """Exit after planar flips and hops."""
        seen = {t}
        todo = deque(seen)
        while todo:
            u = todo.popleft()
            if self.exit(u):
                return True
            for x, f, _ in self.free:
                if u & x == x and u ^ f not in seen:
                    seen.add(u ^ f)
                    todo.append(u ^ f)
        return False

    def cost(self, t):
        if self.stage(t):
            return 0
        return 1 if any(self.stage(t ^ f) for x, f, _ in self.pair if t & x == x) else None


def doubles(W, t):
    return [s for s in W.sites for q in ((s[0]+1, s[1]), (s[0], s[1]+1)) for z in (0, 2)
            if W.has(t, (*s, z), (*q, z)) and W.has(t, (*s, z+1), (*q, z+1))]


def lower(W, t):
    """Shortest walk of any flips and trits to fewer crossings."""
    D = (t & W.cross).bit_count()
    par = {t: None}
    todo = deque(par)
    while todo:
        u = todo.popleft()
        for x, y, c in W.moves:
            if u & x == x and (v := u ^ x ^ y) not in par:
                par[v] = u, len(c)
                if (v & W.cross).bit_count() < D:
                    walk = []
                    while par[v]:
                        v, n = par[v]
                        walk.append({4: 'flip', 6: 'trit'}[n])
                    return walk[::-1]
                todo.append(v)


class Growth:
    def __init__(self, W):
        self.W = W
        self.plan, self.other = W.keep()
        self.val = {}

    def cls(self, t):
        return frozenset(self.W.closure(t, self.plan))

    def key(self, c):
        """(Phi, jewels); Phi = 10**6 if a member has a cancellation."""
        if c not in self.val:
            sets = [self.W.search(t) for t in c]
            self.val[c] = (10**6 if None in sets else max(len(x)+len(y) for x, y in sets),
                           (min(c) & self.W.jewel).bit_count())
        return self.val[c]

    def next(self, c, create=True):
        for t in c:
            for x, f, _ in self.other:
                if t & x == x:
                    u = t ^ f
                    if create or (u & self.W.jewel).bit_count() >= (t & self.W.jewel).bit_count():
                        yield self.cls(u)

    def depth(self, t, cap=3):
        """Least number of non-planar moves to a cancellation or a larger pair."""
        c = self.cls(t)
        f = self.key(c)
        if f[0] == 10**6:
            return 0
        seen, layer = {c}, [c]
        for d in range(1, cap+1):
            new = []
            for u in layer:
                for v in self.next(u):
                    if v not in seen:
                        if self.key(v) > f:
                            return d
                        seen.add(v)
                        new.append(v)
            layer = new
        return f'>{cap}'

    def component(self, t, better, create=True):
        """All classes reached from t; asserts that none is better. Returns their number."""
        c = self.cls(t)
        f = self.key(c)
        seen, todo = {c}, deque([c])
        while todo:
            for v in self.next(todo.popleft(), create):
                if v not in seen:
                    assert not better(f, self.key(v))
                    seen.add(v)
                    todo.append(v)
        return len(seen)


def blocked(W, t, part):
    """Walks along which the sets chosen by part never lose a site never enlarge them."""
    plan, other = W.keep()
    s0 = part(W.search(t))
    seen, todo = {t}, deque([t])
    while todo:
        u = todo.popleft()
        for x, f, _ in plan+other:
            if u & x == x and (v := u ^ f) not in seen:
                s = W.search(v)
                assert s is not None
                s = part(s)
                if s == s0:
                    seen.add(v)
                    todo.append(v)
                else:
                    assert not all(p <= q for p, q in zip(s0, s))
    return len(seen)


def load():
    return json.loads(Path(__file__).with_name('windows.json').read_text())


def size_of(text):
    rows = text.strip().split('\n')
    return len(rows[0].split()[0]), len(rows)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    mode = sys.argv[1]
    if mode == 'rule':
        W = Window(3, 4)
        R = Rule(W)
        for text in load()['rule fails']:
            t = W.read(text)
            assert W.excess(t) > 0 and W.search(t) is not None and not doubles(W, t)
            assert R.cost(t) is None
            # two preliminary moves suffice
            two = any(R.stage(u ^ f2) for x, f, _ in R.pair if t & x == x for u in W.closure(t ^ f, R.free)
                      for x2, f2, _ in R.pair if u & x2 == x2)
            assert two
            print(text)
            print('D', (t & W.cross).bit_count(), 'e', 2*W.excess(t), 'rule fails; two preliminary moves suffice;',
                  'shortest walk to smaller D:', ', '.join(lower(W, t)), '\n', flush=True)
    elif mode == 'variants':
        for name, text in load()['variants'].items():
            W = Window(*size_of(text))
            t = W.read(text)
            half = W.excess(t)
            assert W.search(t) is not None
            print(name, f'(base {W.a}x{W.b}, e = {2*half})')
            print(text)
            G = Growth(W)
            if name.startswith('one set'):
                assert half > 0
                print('windows with the same set:', blocked(W, t, lambda s: s[:1]), 'none leads to a larger one; depth', G.depth(t), '\n')
            elif name.startswith('both sets'):
                assert half > 0
                print('windows with the same pair:', blocked(W, t, lambda s: s), 'none leads to a larger one; depth', G.depth(t), '\n')
            elif name.startswith('no double'):
                assert half > 0
                n = G.component(t, lambda f, g: g != f and g[0] >= f[0] and g[1] >= f[1], create=False)
                print('classes reached without creating a double:', n, 'none has larger Phi or jewels with neither smaller;',
                      'depth with all moves', G.depth(t), '\n')
            else:
                assert half <= 0
                print('classes reached:', G.component(t, lambda f, g: g > f), 'none has a larger pair\n')
    else:
        import growth
        from classes import Classes, classes
        from rule import Rule as Rule1, orbits, stuck
        a, b = map(int, sys.argv[2].split('x'))
        stride = int(sys.argv[3])
        W, K, R1 = Window(a, b), Classes(a, b), Rule1(a, b)
        G, R = Growth(W), Rule(W)

        def mask(t):
            """Dominoes of an edge-set window."""
            M, I, O, J, P = t
            s = lambda p, z: (p % a, p//a, z)
            d = [(s(p, z), s(q, z)) for z, E in enumerate((O, I, J, P)) for k, (p, q) in enumerate(K.B.edges) if E >> k & 1]
            for p in range(a*b):
                d += [(s(p, 1), s(p, 2))]*(M >> p & 1)
                for E, z in ((I, 0), (J, 2)):
                    if not (M | K.B.cover(E)) >> p & 1:
                        d.append((s(p, z), s(p, z+1)))
            return sum(1 << W.dom[frozenset(x)] for x in d)

        st, i, j = Counter(), 0, 0
        for M, w in orbits(K.B):
            for x, c in classes(K, M):
                i += 1
                if i % stride == 0:
                    d = growth.grow(K, c)[0]
                    assert G.depth(mask(c)) == d
                    st['class depth', d] += 1
                    if len(G.val) > 20000:
                        G.val.clear()
            for x, t in stuck(K.B, M):
                j += 1
                if j % stride == 0:
                    R1.memo.clear()
                    assert R.cost(mask(t)) == R1.cost(t)
                    st['rule, preliminary moves', R1.cost(t)] += 1
        print(sys.argv[2], 'stride', stride, {str(k): v for k, v in sorted(st.items(), key=str)}, 'both programs agree')
