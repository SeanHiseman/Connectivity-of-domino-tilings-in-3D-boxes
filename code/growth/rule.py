"""The four-stage rule of notes/GROWTH.md on every positive window of a base (or every stride-th).

usage: python -B rule.py AxB [workers] [stride] [shards per crossing set]
Failing windows go to out/rule_fail_AxB.json.
"""
import json, os, sys, time
from collections import Counter
from functools import lru_cache
from itertools import islice
from multiprocessing import Pool
from window import Base, apply

size = int.bit_count


def patch_patterns():
    """Minimal partial matchings of a two-floor 2x3 patch that can be moved to one with the inner
    middle edge. A patch state is (I, O, V) with V the jewels; other cells are left alone."""
    B = Base(2, 3)
    want = 1 << B.eid[2, 3]
    states = set()
    for V in range(64):
        for I in B.matchings(63 & ~V):
            for O in B.matchings(63 & ~V):
                states.add((I, O, V))
    def nbrs(s):
        I, O, V = s
        for u, v in B.flips:
            for x, y in ((u, v), (v, u)):
                if I & x == x: yield I ^ x ^ y, O, V
                if O & x == x: yield I, O ^ x ^ y, V
        for k, c in enumerate(B.cov):
            if I >> k & 1 and O >> k & 1: yield I ^ 1 << k, O ^ 1 << k, V | c
            if V & c == c: yield I | 1 << k, O | 1 << k, V & ~c
        for q, t, r, r2, p, p2 in B.diag:
            # jewel at q, exterior t-r, inner t-p -> jewel at t, exterior q-r, inner q-p
            if V & q and O & r and I & p: yield I ^ p ^ p2, O ^ r ^ r2, V ^ q ^ t
    good = {s for s in states if s[0] & want}
    todo = list(good)
    for s in todo:
        for n in nbrs(s):
            assert n in states
            if n not in good:
                good.add(n)
                todo.append(n)
    out = []
    for s in sorted(good, key=lambda s: sum(map(size, s))):
        if not any(all(x & y == y for x, y in zip(s, m)) for m in out):
            out.append(s)
    assert len(states) == 1511 and len(good) == 595 and len(out) == 34, (len(states), len(good), len(out))
    return B, out


class Rule:
    def __init__(self, a, b):
        self.B = B = Base(a, b)
        P, pats = patch_patterns()
        self.pat = []
        for p, q in B.edges:
            got = set()
            px, py = p % a, p//a
            dx, dy = q % a-px, q//a-py
            for flip in (1, -1):
                # patch site (x, y): along the edge x, across it y-1
                def f(i):
                    x, y = i % 2, i//2
                    u, v = px+dx*x-dy*(y-1)*flip, py+dy*x+dx*(y-1)*flip
                    return u+a*v if 0 <= u < a and 0 <= v < b else None
                for I, O, V in pats:
                    try:
                        J = sum(1 << B.eid[f(x), f(y)] for k, (x, y) in enumerate(P.edges) if I >> k & 1)
                        Q = sum(1 << B.eid[f(x), f(y)] for k, (x, y) in enumerate(P.edges) if O >> k & 1)
                        W = sum(1 << f(i) for i in range(6) if V >> i & 1)
                    except (KeyError, TypeError):
                        continue
                    got.add((J, Q, W))
            self.pat.append(sorted(got))
        self.memo = {}

    def plain(self, M, I, O):
        """Inner edges of each plain arc: arcs of I + O from crossing to crossing."""
        B = self.B
        ends = M
        while ends:
            p = ends & -ends
            ends ^= p
            i = p.bit_length()-1
            inner = []
            z = 0
            while True:
                E = I if z else O
                for q, k in B.nb[i]:
                    if E >> k & 1:
                        break
                else:
                    q = None    # a hole ends the arc
                if q is None:
                    break
                if z:
                    inner.append(k)
                i = q
                z ^= 1
                if z and M >> i & 1:
                    if ends >> i & 1:
                        ends ^= 1 << i
                        yield inner
                    break

    def supply(self, edges, M, I, O):
        """Disjoint patterns in the slab (M, I, O) for a list of requested edges."""
        B = self.B
        jw = B.full & ~(M | B.cover(I))
        ch = []
        for k in edges:
            c = [(x, y, v) for x, y, v in self.pat[k] if I & x == x and O & y == y and jw & v == v]
            if not c:
                return False
            ch.append(c)
        ch.sort(key=len)
        def rec(i, a, b, c):
            return i == len(ch) or any(rec(i+1, a | x, b | y, c | v) for x, y, v in ch[i]
                                       if not (x & a or y & b or v & c))
        return rec(0, 0, 0, 0)

    def exit(self, t):
        M, I, O, J, P = t
        B = self.B
        if B.reach(M, B.avail(M, I) & B.avail(M, J))[0]:
            return 1
        for e in self.plain(M, I, O):
            if self.supply(e, M, J, P):
                return 2
        for e in self.plain(M, J, P):
            if self.supply(e, M, I, O):
                return 2
        return 0

    @lru_cache(200000)
    def turns(self, E):
        return tuple(E ^ u ^ v for u, v in self.B.flips+[(v, u) for u, v in self.B.flips] if E & u == u)

    def neutral(self, t):
        M, I, O, J, P = t
        for x in self.turns(I): yield M, x, O, J, P
        for x in self.turns(O): yield M, I, x, J, P
        for x in self.turns(J): yield M, I, O, x, P
        for x in self.turns(P): yield M, I, O, J, x
        for m, x, y in self.B.hops(M, I, J): yield m, x, O, y, P

    def level0(self, t):
        """Exit kind reached by planar flips and hops alone, 0 if none."""
        got = self.memo.get(t)
        if got is not None:
            return got
        seen = {t}
        todo = [t]
        ans = 0
        for u in todo:
            ans = self.memo.get(u) or self.exit(u)
            if ans:
                break
            for v in self.neutral(u):
                if v not in seen:
                    seen.add(v)
                    todo.append(v)
        if len(self.memo) > 600000:
            self.memo.clear()
        for u in seen:
            self.memo[u] = ans
        return ans

    def setups(self, t):
        M, I, O, J, P = t
        for k, x, y in self.B.slab_moves(M, I, O):
            if k[0] != 'f': yield M, x, y, J, P
        for k, x, y in self.B.slab_moves(M, J, P):
            if k[0] != 'f': yield M, I, O, x, y

    def cost(self, t):
        if self.level0(t):
            return 0
        if any(self.level0(u) for u in self.setups(t)):
            return 1
        return None


def stuck(B, M):
    """Positive windows over M with no double and no direct cancellation, one per floor reversal,
    with weight 2 or 1."""
    slabs = {}
    for I in B.matchings(B.full & ~M):
        A = B.avail(M, I)
        for O in B.matchings(M | B.cover(I)):
            if not I & O:
                slabs.setdefault(A, []).append((size(O)-size(I), I, O))
    keys = sorted(slabs)
    for A in keys:
        for A2 in keys:
            if A2 < A or B.reach(M, A & A2)[0]:
                continue
            for d, I, O in slabs[A]:
                for d2, J, P in slabs[A2]:
                    if d+d2 > 0 and (A < A2 or (I, O) <= (J, P)):
                        yield (1 if (I, O) == (J, P) else 2), (M, I, O, J, P)


def orbits(B):
    syms = B.symmetries()
    out = []
    for M in B.independent():
        if size(M) > 1:
            orb = {apply(s, M) for s, _ in syms}
            if M == min(orb):
                out.append((M, len(orb)))
    return out


def canon(B, t):
    """Least image of a window under the rectangle's symmetries and the floor reversal."""
    M, I, O, J, P = t
    return min(v for s, e in B.symmetries() for m, i, o, j, p in [(apply(s, M), *(apply(e, x) for x in (I, O, J, P)))]
               for v in ((m, i, o, j, p), (m, j, p, i, o)))


R = None
def start(a, b):
    global R
    R = Rule(a, b)


def job(args):
    M, w, i, stride = args
    st = Counter()
    bad = []
    for x, t in islice(stuck(R.B, M), i, None, stride):
        c = R.cost(t)
        st[c] += w*x
        if c is None:
            bad.append(t)
    return M, st, bad


if __name__ == '__main__':
    a, b = map(int, sys.argv[1].split('x'))
    n = int(sys.argv[2]) if len(sys.argv) > 2 else 5
    t0 = time.time()
    B = Base(a, b)
    stride = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    sh = int(sys.argv[4]) if len(sys.argv) > 4 else 1
    todo = [(M, w, i*stride, sh*stride) for M, w in sorted(orbits(B), key=lambda x: size(x[0])) for i in range(sh)]
    st, bad = Counter(), []
    with Pool(n, start, (a, b)) as pool:
        for M, s, f in pool.imap_unordered(job, todo):
            st.update(s)
            bad += f
    print(sys.argv[1], 'stride', stride, 'stuck', sum(st.values()), 'no preliminary', st[0], 'one', st[1], 'FAIL', st[None],
          'representatives', len({canon(B, t) for t in bad}), 'seconds', round(time.time()-t0, 1), flush=True)
    if bad:
        os.makedirs('out', exist_ok=True)
        json.dump(bad, open(f'out/rule_fail_{sys.argv[1]}.json', 'w'))
