"""Print a tiling floor by floor with its slab curves.  python -B six_show.py a b N hex

Symbols: > < partner along +x/-x, v ^ along +y/-y (y down the page), + up a floor, - down.
"""
import sys

from six_loops import Shape, analyse


def show(t, a, b, N):
    s = a * b
    rows = []
    for y in range(b):
        line = []
        for z in range(N):
            cell = ''
            for x in range(a):
                i = x + a * y + s * z
                d = t[i] - i
                cell += {1: '>', -1: '<', a: 'v', -a: '^', s: '+', -s: '-'}[d]
            line.append(cell)
        rows.append('  '.join(line[j] + ' ' + line[j + 1] if j + 1 < N else line[j]
                              for j in range(0, N, 2)))
    print('floors ' + '   '.join(f'{2*j},{2*j+1}'.ljust(2 * a + 1) for j in range(N // 2)))
    for r in rows:
        print('       ' + r)
    sh = Shape(a, b, N)
    A = analyse(t, sh)
    xy = lambda p: (p % a, p // a)
    for j, P in enumerate(A['pairs']):
        print(f'pair {j}: arcs {[[xy(p) for p in arc] for arc in P["arcs"]]}, cycles '
              f'{[[xy(p) for p in c] for c in P["cycles"]]}, through {[xy(p) for p in P["through"]]}, '
              f'jewels {len(P["jewels"])}')
    print(f'E={A["E"]} O={A["O"]} through={A["thr"]} loops={len(A["loops"])} '
          f'X_ca={A["X_ca"]} X_aa={A["X_aa"]}')
    return A


if __name__ == '__main__':
    a, b, N = map(int, sys.argv[1:4])
    show(bytes.fromhex(sys.argv[4]), a, b, N)
