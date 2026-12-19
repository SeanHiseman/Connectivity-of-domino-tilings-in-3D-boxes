"""Search for flip-isolated tilings with no trit of a given sign (local extremes of the twist).

Usage: python sat_local.py L M N forbid K [minTw|none|post] [maxflips]
  post: enumerate seeds without a twist constraint and test Tw >= 1 in Python.
Uncertified SAT results are evidence only. The flip bound applies to the seed.
  forbid = -1: no flips and no twist-lowering trit (a local minimum of the twist)
  forbid = +1: no flips and no twist-raising trit (a local maximum)
Enumerates up to K such tilings and prints their twists.
With minTw, only tilings of twist >= minTw are allowed (sound one-way encoding:
each positive pair term implies both dominoes, both dominoes imply each negative
term, and a cardinality constraint bounds the signed sum).
"""
import sys
from collections import Counter, defaultdict
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
import landscape as Ls


def sign_table():
    table = defaultdict(set)
    for dims in [(2, 3, 3), (3, 2, 3), (3, 3, 2), (2, 3, 4), (3, 2, 4), (4, 3, 2)]:
        n, pos, idx, squares, hexes = Ls.setup(*dims)
        for t in Ls.tilings(*dims):
            w0 = None
            for h in hexes:
                for s in (0, 1):
                    if all(t[h[(s + 2 * k) % 6]] == h[(s + 2 * k + 1) % 6] for k in range(3)):
                        if w0 is None:
                            w0 = Ls.twist4(t, pos)
                        u = bytearray(t)
                        for k in range(3):
                            p, q = h[(s + 2 * k + 1) % 6], h[(s + 2 * k + 2) % 6]
                            u[p] = q; u[q] = p
                        delta = Ls.twist4(bytes(u), pos) - w0
                        assert w0 % 4 == 0 and abs(delta) == 4
                        d = delta // 4
                        org = tuple(min(pos[c][i] for c in h) for i in range(3))
                        rel = tuple(tuple(pos[c][i] - org[i] for i in range(3)) for c in h)
                        table[(rel, s)].add(d)
    assert len(table) == 8 and all(len(v) == 1 for v in table.values())
    return {k: v.pop() for k, v in table.items()}


def main(L, M, N, forbid, K, minTw=None, maxflips=0):
    sgn = sign_table()
    n, pos, idx, squares, hexes = Ls.setup(L, M, N)
    var = {}
    def v(a, b):
        key = (min(a, b), max(a, b))
        if key not in var:
            var[key] = len(var) + 1
        return var[key]
    clauses = []
    for a in range(n):
        x, y, z = pos[a]
        nb = []
        for (dx, dy, dz) in [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]:
            if 0 <= x + dx < L and 0 <= y + dy < M and 0 <= z + dz < N:
                nb.append(v(a, idx(x + dx, y + dy, z + dz)))
        clauses.append(nb)
        for i in range(len(nb)):
            for j in range(i + 1, len(nb)):
                clauses.append([-nb[i], -nb[j]])
    flipcfg = []
    for (a, b, c, d) in squares:
        flipcfg.append([v(a, b), v(c, d)])
        flipcfg.append([v(a, d), v(b, c)])
    if maxflips == 0:
        for cfg in flipcfg:
            clauses.append([-l for l in cfg])
    nforb = 0
    for h in hexes:
        org = tuple(min(pos[c][i] for c in h) for i in range(3))
        rel = tuple(tuple(pos[c][i] - org[i] for i in range(3)) for c in h)
        for s in (0, 1):
            if sgn[(rel, s)] == forbid:
                clauses.append([-v(h[(s + 2 * k) % 6], h[(s + 2 * k + 1) % 6]) for k in range(3)])
                nforb += 1
    inv = {i: e for e, i in var.items()}
    top = [len(var)]
    if minTw not in (None, 'post'):
        pos_lits, neg_lits = [], []
        for a in range(n):
            for b in range(n):
                pa, pb = pos[a], pos[b]
                # horizontal domino d0 at a (with partner a2), d1 at b (partner b2), same column, b above a
                if pa[:2] != pb[:2] or pb[2] <= pa[2]:
                    continue
                for (dx0, dy0) in [(1, 0), (-1, 0), (0, 1), (0, -1)]:
                    a2 = (pa[0] + dx0, pa[1] + dy0, pa[2])
                    if not (0 <= a2[0] < L and 0 <= a2[1] < M):
                        continue
                    for (dx1, dy1) in [(1, 0), (-1, 0), (0, 1), (0, -1)]:
                        if (dx0 == 0) == (dx1 == 0):
                            continue  # parallel
                        b2 = (pb[0] + dx1, pb[1] + dy1, pb[2])
                        if not (0 <= b2[0] < L and 0 <= b2[1] < M):
                            continue
                        ia2, ib2 = idx(*a2), idx(*b2)
                        def vec(c1, c2):
                            P1, P2 = pos[c1], pos[c2]
                            bl, wh = (P1, P2) if sum(P1) % 2 == 0 else (P2, P1)
                            return (bl[0] - wh[0], bl[1] - wh[1])
                        v0, v1 = vec(a, ia2), vec(b, ib2)
                        w = v1[0] * v0[1] - v1[1] * v0[0]
                        d0, d1 = v(a, ia2), v(b, ib2)
                        top[0] += 1; t = top[0]
                        if w > 0:
                            clauses.append([-t, d0]); clauses.append([-t, d1]); pos_lits.append(t)
                        else:
                            clauses.append([-d0, -d1, t]); neg_lits.append(t)
        # sum(pos) - sum(neg) >= 4*minTw  <=>  sum(pos) + sum(not neg) >= |neg| + 4*minTw
        enc = CardEnc.atleast(lits=pos_lits + [-q for q in neg_lits], bound=len(neg_lits) + 4 * minTw,
                              top_id=top[0], encoding=EncType.sortnetwrk)
        clauses.extend(enc.clauses)
        top[0] = max(top[0], enc.nv)  # reserve the sorting network's auxiliaries
        print(f'twist terms: {len(pos_lits)} positive, {len(neg_lits)} negative; card clauses {len(enc.clauses)}')
    if maxflips > 0:
        fv = []
        for cfg in flipcfg:
            top[0] += 1
            clauses.append([-l for l in cfg] + [top[0]]); fv.append(top[0])
        enc2 = CardEnc.atmost(lits=fv, bound=maxflips, top_id=top[0], encoding=EncType.seqcounter)
        clauses.extend(enc2.clauses)
    tw = Counter()
    examples = {}
    with Cadical153(bootstrap_with=clauses) as S:
        for it in range(K):
            if not S.solve():
                print('solver exhausted after', it, 'seeds (uncertified)')
                break
            model = [l for l in S.get_model() if l > 0 and l in inv]
            part = [0] * n
            for l in model:
                a, b = inv[l]
                part[a] = b; part[b] = a
            t = bytes(part) if n <= 256 else tuple(part)
            w = Ls.twist4(t, pos)
            assert w % 4 == 0
            w //= 4
            if minTw == 'post':
                if it % 1000 == 999:
                    print('checked', it + 1, 'seeds', flush=True)
                if w < 1:
                    S.add_clause([-l for l in model])
                    continue
            else:
                assert minTw is None or w >= minTw
            tw[w] += 1
            examples.setdefault(w, t)
            flips = 0
            for kind, u in Ls.moves(t, squares, hexes):
                delta = Ls.twist4(u, pos) - 4 * w
                if kind == 'f':
                    assert delta == 0
                    flips += 1
                else:
                    assert abs(delta) == 4 and delta != 4 * forbid
            assert flips <= maxflips
            if maxflips > 0 and forbid:
                # The seed bound does not bound the size of its component.
                comp = {t}; stack = [t]; exit_found = False
                while stack and len(comp) < 10000 and not exit_found:
                    x = stack.pop()
                    for kind, u in Ls.moves(x, squares, hexes):
                        delta = Ls.twist4(u, pos) - 4 * w
                        assert abs(delta) == (0 if kind == 'f' else 4)
                        if kind == 'f' and u not in comp:
                            comp.add(u); stack.append(u)
                        elif kind == 't' and delta == 4 * forbid:
                            exit_found = True
                            break
                status = 'found' if exit_found else ('unknown (cap)' if stack else 'absent')
                print(f'  solution twist {w}: {len(comp)} discovered, trit of sign {forbid} {status}')
                if not exit_found:
                    print('  seed', list(t), flush=True)
                    if not stack and (minTw == 'post' or (minTw == 1 and forbid == -1)):
                        break
            S.add_clause([-l for l in model])
    fl = 'no flip' if maxflips == 0 else f'at most {maxflips} flips'
    tr = {-1: 'no down-trit', 1: 'no up-trit', 0: 'any trits'}[forbid]
    bound = '1 (post-filter)' if minTw == 'post' else minTw
    kind = f'{fl}, {tr}' + ('' if minTw is None else f', twist >= {bound}')
    print(f'box {L}x{M}x{N}, {kind}: found {sum(tw.values())} (seed cap {K}); twist counts {dict(sorted(tw.items()))}')
    return examples


if __name__ == '__main__':
    L, M, N, forbid, K = map(int, sys.argv[1:6])
    minTw = sys.argv[6] if len(sys.argv) > 6 else 'none'
    if minTw != 'post':
        minTw = None if minTw == 'none' else int(minTw)
    maxflips = int(sys.argv[7]) if len(sys.argv) > 7 else 0
    ex = main(L, M, N, forbid, K, minTw, maxflips)
    for w, t in sorted(ex.items()):
        print(w, list(t))
