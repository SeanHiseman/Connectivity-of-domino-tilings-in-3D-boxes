"""A flip that changes the enclosure count (notes/LOOPS.md section 5: it is not a flip invariant).

    python -B six_enc.py a b N [seed]

Random flip/trit walks from uncertified SAT samples (six_stress.sat_samples, isolated
tilings with E > 0) until a flip changes enc = X_ca / 4.  The example is checked three
ways: landscape.moves confirms the flip; enc is computed by six_loops.analyse (cross terms)
and by the per-crossing winding formula of six_taskd.part3 (windings of closed curves of
the two adjacent pairs around each crossing).  The pair is written to six_out/enc_flip.json
(with keepE: a flip that keeps E fixed, six_out/enc_flip_keepE.json).
"""
import json
import random
import sys

import landscape as ls
from six_loops import analyse
from six_stress import BitBox, sat_samples
from six_taskd import heights, w_site


def enc_by_crossings(t, A, L, M, N):
    s = L * M
    wd = [[heights([(p % L, p // L) for p in c]) for c in A['pairs'][k]['cycles']] for k in range(N // 2)]
    tot = 0
    for g in range(2, N, 2):
        k = g // 2 - 1
        for p in range(s):
            if t[p + s * (g - 1)] == p + s * g:
                r = 1 if (p % L + p // L) % 2 == 0 else -1
                tot += -r * sum(w_site(h, (p % L, p // L)) for h in wd[k] + wd[k + 1])
    return tot


def main(a, b, N, seed=11, keepE=False):
    box = BitBox(a, b, N)
    rnd = random.Random(seed)
    for t0 in sat_samples(box, 'iso', 200, seed):
        x = box.encode(t0)
        e = analyse(box.decode(x), box.sh)['X_ca']
        for _ in range(400):
            opts = [(w, 'flip') for w in box.moves(x, box.flips)] + [(w, 'trit') for w in box.moves(x, box.trits)]
            y, kind = rnd.choice(opts)
            e2 = analyse(box.decode(y), box.sh)['X_ca']
            if kind == 'flip' and e2 != e and (not keepE or box.pot(y)[0] == box.pot(x)[0]):
                T, U = box.decode(x), box.decode(y)
                assert any(v == U for _, v in ls.moves(T, box.squares, []))
                A, B = analyse(T, box.sh), analyse(U, box.sh)
                f0, f1 = enc_by_crossings(T, A, a, b, N), enc_by_crossings(U, B, a, b, N)
                assert f0 == A['X_ca'] / 4 and f1 == B['X_ca'] / 4
                diff = sorted({(i % a, (i // a) % b, i // (a * b)) for i in range(len(T)) if T[i] != U[i]})
                print(f'{a}x{b}x{N}: flip changes enc from {A["X_ca"] / 4} to {B["X_ca"] / 4} '
                      f'(formula: {f0} -> {f1}); E {A["E"]} -> {B["E"]}; cubes {diff}')
                json.dump({'box': [a, b, N], 'T': T.hex(), 'U': U.hex(), 'enc': [float(f0), float(f1)],
                           'cubes': diff}, open(f'six_out/enc_flip{"_keepE" if keepE else ""}.json', 'w'))
                return T, U
            x, e = y, e2
    print('no example found')


if __name__ == '__main__':
    a, b, N = map(int, sys.argv[1:4])
    main(a, b, N, int(sys.argv[4]) if len(sys.argv) > 4 else 11, 'keepE' in sys.argv)
