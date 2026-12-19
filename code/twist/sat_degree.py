"""Tilings of a box with at most k available moves (flips and trits).

Usage: python sat_degree.py L M N k K
Finds up to K tilings with at most k moves. For each one with exactly one move it
applies that move and reports the number of moves of the result: a pair in which
both tilings have exactly one move would be a component of size 2, so the box
would not be connected.
"""
import sys
from collections import Counter
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
import landscape as Ls


def main(L, M, N, k, K):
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
    configs = []
    for (a, b, c, d) in squares:
        configs.append([v(a, b), v(c, d)])
        configs.append([v(a, d), v(b, c)])
    for h in hexes:
        for s in (0, 1):
            configs.append([v(h[(s + 2 * j) % 6], h[(s + 2 * j + 1) % 6]) for j in range(3)])
    inv = {i: e for e, i in var.items()}
    top = len(var)
    mvars = []
    for cfg in configs:
        top += 1
        clauses.append([-l for l in cfg] + [top])  # config present -> move var true
        mvars.append(top)
    enc = CardEnc.atmost(lits=mvars, bound=k, top_id=top, encoding=EncType.seqcounter)
    clauses.extend(enc.clauses)
    deg = Counter(); pair_deg = Counter(); found_pair = None
    with Cadical153(bootstrap_with=clauses) as S:
        for it in range(K):
            if not S.solve():
                break
            model = [l for l in S.get_model() if l > 0 and l in inv]
            part = [0] * n
            for l in model:
                a, b = inv[l]
                part[a] = b; part[b] = a
            t = bytes(part)
            mv = list(Ls.moves(t, squares, hexes))
            deg[len(mv)] += 1
            if len(mv) == 1:
                d2 = len(list(Ls.moves(mv[0][1], squares, hexes)))
                pair_deg[d2] += 1
                if d2 == 1 and found_pair is None:
                    found_pair = (t, mv[0][1])
            S.add_clause([-l for l in model])
    print(f'box {L}x{M}x{N}, at most {k} moves: {sum(deg.values())} found (cap {K}); '
          f'by number of moves {dict(sorted(deg.items()))}; neighbours of 1-move tilings have '
          f'{dict(sorted(pair_deg.items()))} moves')
    if found_pair:
        print('SIZE-2 COMPONENT:', list(found_pair[0]), list(found_pair[1]))


if __name__ == '__main__':
    main(*map(int, sys.argv[1:6]))
