# Independent check of a BAD case of single.py in a real box: rebuild R with cell coordinates, use order.linked, check that the holes can be partners of earlier cells.
import sys, random, ast
from stairs import E, add, box, match, has
from order import linked, test
from octant import draw
rnd = random.Random(1)
for line in open(sys.argv[1]):
    if not line.startswith('BAD'): continue
    D = ast.literal_eval(line[line.index('D (')+2:line.index(' H ')]); H = [tuple(u) for u in ast.literal_eval(line[line.index(' H ')+3:])]; t = sum(D)
    for side in (t+1, t+2):
        n = (side, side, side); far = (side-1,)*3; B = box(*n); cell = lambda u: tuple(a-b for a, b in zip(far, u)); c = cell(D); s = sum(c)
        R = {x for x in B if sum(x) >= s+2} | {cell(u) for u in H} | {c}; T = match(R, rnd); holes = [x for x in B if sum(x) == s+1 and x not in R]; low = {x for x in B if sum(x) == s and x != c}; mate = {}
        def aug(b, vis):
            for e in E:
                a = add(b, tuple(-v for v in e))
                if a in low and a not in vis:
                    vis.add(a)
                    if a not in mate or aug(mate[a], vis): mate[a] = b; return True
            return False
        realizable = all(aug(b, set()) for b in holes); dirs, ok = test(R, T, c, rnd, __import__('collections').Counter())
        print('D', D, 'box', n, 'tiling', T is not None, 'directions', dirs, 'links', [linked(R, T, c, i, j, rnd) for i, j in ((0, 1), (0, 2), (1, 2))], 'joined', ok, 'holes are partners of earlier cells', realizable, '(', len(holes), 'holes,', len(low), 'cells )')
    print('\n'.join(draw(set(H), t-1)), '\n')
