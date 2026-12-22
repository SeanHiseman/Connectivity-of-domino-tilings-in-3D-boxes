"""Tilings, moves and the search for notes/SLAB.md.

Cells are p + s*z for site index p and floor z.  A partner array t has t[i] = j for a domino {i, j} and t[i] = i for
an omitted cell.  Moves are flips (unit squares) and trits (a unit cube minus two opposite corners).
"""
from collections import deque


class Base:
    def __init__(self, sites, floors=4):
        self.sites = sorted(set(sites), key=lambda p: (p[1], p[0]))
        self.s = s = len(self.sites)
        self.F = floors
        self.sid = {p: i for i, p in enumerate(self.sites)}
        self.n = s * floors
        sid = self.sid
        cell = lambda p, z: sid[p] + s * z
        self.cell = cell
        # base edges and unit squares
        self.edges = []
        for (x, y) in self.sites:
            for q in ((x + 1, y), (x, y + 1)):
                if q in sid:
                    self.edges.append((sid[(x, y)], sid[q]))
        self.usq = []
        for (x, y) in self.sites:
            sq = [(x, y), (x + 1, y), (x + 1, y + 1), (x, y + 1)]
            if all(q in sid for q in sq):
                self.usq.append(sq)
        squares = []
        for z in range(floors):
            for sq in self.usq:
                squares.append([cell(q, z) for q in sq])
        for (p, q) in self.edges:
            for z in range(floors - 1):
                squares.append([p + s * z, q + s * z, q + s * (z + 1), p + s * (z + 1)])
        self.squares = squares
        hexes = []
        for sq in self.usq:
            (x, y) = sq[0]
            for z in range(floors - 1):
                corners = [((x + i, y + j), z + k) for i in (0, 1) for j in (0, 1) for k in (0, 1)]
                for c0 in corners:
                    if c0[0][0] != x:
                        continue
                    c1 = ((2 * x + 1 - c0[0][0], 2 * y + 1 - c0[0][1]), 2 * z + 1 - c0[1])
                    rest = [c for c in corners if c != c0 and c != c1]
                    adj = lambda c, d: abs(c[0][0] - d[0][0]) + abs(c[0][1] - d[0][1]) + abs(c[1] - d[1]) == 1
                    cyc = [rest[0]]
                    while len(cyc) < 6:
                        cyc.append(next(c for c in rest if c not in cyc and adj(cyc[-1], c)))
                    assert adj(cyc[-1], cyc[0])
                    hexes.append([cell(*c) for c in cyc])
        self.hexes = hexes
        # forward neighbours for the enumeration (partner of the least free cell is a later cell)
        self.fwd = []
        for i in range(self.n):
            p, z = self.sites[i % s], i // s
            out = []
            for d in ((1, 0), (-1, 0), (0, 1), (0, -1)):
                q = (p[0] + d[0], p[1] + d[1])
                if q in sid and cell(q, z) > i:
                    out.append(cell(q, z))
            if z + 1 < floors:
                out.append(i + s)
            self.fwd.append(sorted(out))
        self.colour = [(x + y) % 2 for (x, y) in self.sites]

    # ---- moves
    def flips(self, t):
        for (a, b, c, d) in self.squares:
            if t[a] == b and t[c] == d:
                u = bytearray(t); u[a] = d; u[d] = a; u[b] = c; u[c] = b
                yield bytes(u)
            elif t[a] == d and t[b] == c:
                u = bytearray(t); u[a] = b; u[b] = a; u[c] = d; u[d] = c
                yield bytes(u)

    def trits(self, t):
        for h in self.hexes:
            for s0 in (0, 1):
                if all(t[h[(s0 + 2 * k) % 6]] == h[(s0 + 2 * k + 1) % 6] for k in range(3)):
                    u = bytearray(t)
                    for k in range(3):
                        p, q = h[(s0 + 2 * k + 1) % 6], h[(s0 + 2 * k + 2) % 6]
                        u[p] = q; u[q] = p
                    yield bytes(u)


def rect(a, b):
    return [(x, y) for x in range(a) for y in range(b)]


def slab_tilings(B2, holes0, holes1):
    """All tilings of floors 0, 1 without the cells holes0 of floor 0 and holes1 of floor 1."""
    n, s, fwd = B2.n, B2.s, B2.fwd
    part = [-1] * n
    for p in holes0:
        part[p] = p
    for p in holes1:
        part[p + s] = p + s
    res = []

    def rec(i):
        while i < n and part[i] >= 0:
            i += 1
        if i == n:
            res.append(bytes(part))
            return
        for j in fwd[i]:
            if part[j] < 0:
                part[i] = j; part[j] = i
                rec(i + 1)
                part[i] = part[j] = -1
    rec(0)
    return res


def lreach(B2, t, m1, m2):
    """The original search of SLAB section 1, from crossing m1 to crossing m2."""
    s = B2.s
    jewel = lambda p: t[p] == p + s
    nb = B2.nb
    c0 = B2.colour[m1]
    seen = {m1}
    dq = deque([m1])
    while dq:
        p = dq.popleft()
        if B2.colour[p] == c0:
            for q in nb[p]:
                if q == m2:
                    return True
                if q not in seen:
                    seen.add(q)
                    dq.append(q)
        else:
            for q in nb[p]:
                if q not in seen and q != m2 and q != m1 and (t[p + s] == q + s or (jewel(p) and jewel(q))):
                    seen.add(q)
                    dq.append(q)
    return False
