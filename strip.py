# Transfer-matrix search over height classes of L x M x 3 for fixed width L and every length M.
# Classes are canonical clean tilings (classenum.py), built row by row.  A witness pair within distance
# `radius` (Section 6, pushes by localpush.py) is checked as soon as both of its corners are determined,
# and a partial class containing one is discarded.  The search reports nonplanar classes without such a
# pair: by length with `count`, or for all lengths at once with `reach` (a finite graph search).
# usage: python strip.py L radius count Mmax   (radius none: no pruning, counts all classes)
#        python strip.py L radius reach
import sys
from collections import defaultdict
from localpush import pushes

DX = ((1, 0), (0, 1), (-1, 0), (0, -1))
L = int(sys.argv[1])
RADIUS = None if sys.argv[2] == 'none' else int(sys.argv[2])
W = L + 1

def dirs(s):
    if s[0] == 'C': return (s[1], s[2], s[3])
    if s[0] == 'U': return (s[1], None, None)
    return (None, None, s[1])

_rows = {}
def rows(inc):
    """rows whose cells pointing S are exactly inc[x] (floors), with horizontal consistency."""
    if inc in _rows: return _rows[inc]
    out = []; st = [None] * L
    def rec(x):
        if x == L: out.append(tuple(st)); return
        need = [None] * 3; forbid = [set(), set(), set()]
        for z in range(3):
            if z in inc[x]: need[z] = 3
            else: forbid[z].add(3)
        if x == 0:
            for z in range(3): forbid[z].add(2)
        else:
            nd = dirs(st[x - 1])
            for z in range(3):
                if nd[z] == 0:
                    if need[z] is not None: return
                    need[z] = 2
                else: forbid[z].add(2)
        if x == L - 1:
            for z in range(3): forbid[z].add(0)
        cand = lambda z: [need[z]] if need[z] is not None else [d for d in (0, 1) if d not in forbid[z]]
        opts = []
        for d0 in cand(0):
            for d1 in cand(1):
                if d1 == d0: continue
                for d2 in cand(2):
                    if d2 == d1: continue
                    opts.append(('C', d0, d1, d2))
        if need[1] is None and need[2] is None:
            for d0 in cand(0): opts.append(('U', d0))
        if need[0] is None and need[1] is None:
            for d2 in cand(2):
                if d2 == 2 and st[x - 1][0] == 'W': continue      # W-W single strand: not canonical
                opts.append(('W', d2))
        for o in opts:
            st[x] = o; rec(x + 1)
        st[x] = None
    rec(0)
    _rows[inc] = out
    return out

def outif(row):
    return tuple(frozenset(z for z in range(3) if dirs(s)[z] == 1) for s in row)

EMPTY = tuple(frozenset() for _ in range(L))

def partial_single(prev, row):
    """single flags of row's U-sites, None where the partner lies in the next row (pending)."""
    res = []
    for x, s in enumerate(row):
        if s[0] != 'U': res.append(False); continue
        d = s[1]
        if d == 1: res.append(None)
        elif d == 3: res.append(prev is not None and prev[x][0] == 'U')
        else: res.append(row[x + DX[d][0]][0] == 'U')
    return tuple(res)

def finalize_single(part, row, nxt):
    return tuple((nxt is not None and nxt[x][0] == 'U') if f is None else f for x, f in enumerate(part))

SG = ((0, 1), (1, -1), (2, 1))
def level_H(j, below, above):
    """H(i, j) for i = 0..L, given rows j-1 (below) and j (above); None rows at the boundary."""
    h = [-(j % 2)]
    for i in range(L):
        s = 1 if (i + j) % 2 == 0 else -1
        m = 0
        if below is not None and above is not None:
            m = sum(sg for z, sg in SG if dirs(below[i])[z] == 1)
        h.append(h[-1] + s * (1 - 4 * m))
    return tuple(h)

def level_flags(j, below, above, sb, sa):
    """(low, up) per corner of level j; boundary corners are both."""
    if below is None or above is None: return tuple((True, True) for _ in range(W))
    out = [(True, True)]
    for i in range(1, L):
        sts = (below[i - 1], below[i], above[i], above[i - 1])
        sgl = (sb[i - 1], sb[i], sa[i], sa[i - 1])
        f = pushes(sts, sgl, i, j)
        out.append((-1 in f, 1 in f))
    out.append((True, True))
    return tuple(out)

# planar distance d(b, a) for corners within distance 2, from a reference board in the same convention
from central import Board
_ref = Board(L, 8)
def dist(ib, jb, ia, ja):
    t = 2 * ((min(jb, ja) - 2) // 2)                 # shift by an even number of levels into 2..6
    return int(_ref.D[ib + W * (jb - t), ia + W * (ja - t)])

# check: the local distance agrees with the full one for all pairs within distance two, lengths 2..10
for _M in range(2, 11):
    _B = Board(L, _M)
    assert all(dist(ib, jb, ia, ja) == _B.D[ib + W * jb, ia + W * ja] for jb in range(_M + 1) for ib in range(W)
               for ja in range(_M + 1) for ia in range(W) if 0 < abs(ia - ib) + abs(ja - jb) <= 2)

def witness(levels):
    """levels: list of (j, H tuple, flags tuple, is_boundary_level); test pairs involving the last level."""
    if RADIUS is None: return False
    jN, HN, FN, bN = levels[-1]
    for (j, H, F, bl) in levels:
        if jN - j > RADIUS: continue
        for ia in range(W):
            for ib in range(W):
                for (ja, Ha, Fa, ba, jb, Hb, Fb, bb) in ((jN, HN, FN, bN, j, H, F, bl), (j, H, F, bl, jN, HN, FN, bN)):
                    if abs(ia - ib) + abs(ja - jb) > RADIUS or (ia, ja) == (ib, jb): continue
                    a_bd = ba or ia in (0, L); b_bd = bb or ib in (0, L)
                    if a_bd and b_bd: continue
                    if not Fa[ia][0] or not Fb[ib][1]: continue
                    if Ha[ia] - Hb[ib] > dist(ib, jb, ia, ja): return True
    return False

# A state describes a partial class as far as later rows are concerned:
# (par, prev, last, sp, sl, levs, nonpl) = parity of the index of the last row; interned ids of the last two
# rows (prev is None while one row is placed) and of their single flags (the last row's still partial);
# levs = stored lines (offset, H id, flags id, boundary), offset counted down from the line computed next,
# which is the line below the last row; nonpl = some site so far is central.
_ids = {}; _vals = []
def I(v):
    k = _ids.get(v)
    if k is None: k = _ids[v] = len(_vals); _vals.append(v)
    return k
V = _vals.__getitem__

_lvl = {}
def level(par, prev, last, sp, sl):
    k = (par, prev, last, sp, sl)
    if k not in _lvl:
        j = 2 + par
        _lvl[k] = (I(level_H(j, V(prev), V(last))), I(level_flags(j, V(prev), V(last), V(sp), V(sl))))
    return _lvl[k]

_wit = {}
def wit(par, levs):
    """witness pair involving the newest line (offset 0), whose index has parity par."""
    k = (par, levs)
    if k not in _wit:
        j = 4 + par
        _wit[k] = witness([(j - o, V(h), V(f), b) for (o, h, f, b) in levs])
    return _wit[k]

H0 = I(level_H(0, None, None)); FB = I(level_flags(0, None, None, None, None))
HB = {par: I(level_H(2 + par, None, None)) for par in (0, 1)}
central = lambda row: any(s[0] == 'C' for s in row)

def start():
    return [(0, I(None), I(r), I(None), I(partial_single(None, r)), ((0, H0, FB, True),), central(r))
            for r in rows(EMPTY)]

def newest(s, nxt):
    """stored lines once the line below the last row is determined (nxt = row above, or None)."""
    par, prev, last, sp, sl, levs, nonpl = s
    slf = I(finalize_single(V(sl), V(last), nxt))
    if V(prev) is None: return slf, levs                      # that line is the bottom boundary, stored
    h, f = level(par, prev, last, sp, slf)
    lv = levs + ((0, h, f, False),)
    return slf, (None if wit(par, lv) else lv)

def succ(s):
    par, prev, last, sp, sl, levs, nonpl = s
    lastrow = V(last)
    for nxt in rows(outif(lastrow)):
        if any(a[0] == 'W' and a[1] == 1 and b[0] == 'W' for a, b in zip(lastrow, nxt)): continue  # W-W strand
        slf, lv = newest(s, nxt)
        if lv is None: continue
        lv = tuple((o + 1, h, f, b) for (o, h, f, b) in lv if o + 1 <= 2)
        yield (1 - par, last, I(nxt), slf, I(partial_single(lastrow, nxt)), lv, s[6] or central(nxt))

def closes(s):
    """the class may end after the last row, with no witness pair within the radius."""
    par = s[0]
    if outif(V(s[2])) != EMPTY: return False
    _, lv = newest(s, None)
    if lv is None: return False
    lv = tuple((o + 1, h, f, b) for (o, h, f, b) in lv if o + 1 <= 2) + ((0, HB[1 - par], FB, True),)
    return not wit(1 - par, lv)

if __name__ == "__main__":
    if sys.argv[3] == 'count':
        Mmax = int(sys.argv[4])
        cur = defaultdict(int)
        for s in start(): cur[s] += 1
        for M in range(1, Mmax + 1):
            tot = sum(c for s, c in cur.items() if closes(s)); nonpl = sum(c for s, c in cur.items() if s[6] and closes(s))
            print(L, 'x', M, 'radius', RADIUS, 'classes kept', tot, 'nonplanar kept', nonpl, 'states', len(cur), flush=True)
            if M == Mmax: break
            nxt = defaultdict(int)
            for s, c in cur.items():
                for t in succ(s): nxt[t] += c
            cur = nxt
    else:
        seen = set(start()); todo = list(seen); bad = 0; it = 0
        while todo:
            s = todo.pop(); it += 1
            if s[6] and closes(s):
                bad += 1
                if bad <= 3: print("NONPLANAR CLASS WITHOUT A NEARBY WITNESS PAIR", flush=True)
            for t in succ(s):
                if t not in seen: seen.add(t); todo.append(t)
            if it % 200000 == 0: print('  explored', it, 'states', len(seen), flush=True)
        print(L, 'radius', RADIUS, 'reachable states', len(seen), 'accepting (nonplanar, no witness pair)', bad, flush=True)
