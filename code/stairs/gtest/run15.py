import sys, json
sys.path.insert(0, '.')
from itertools import product
from gall import run, lvl

def C15(variant):
    t = 15
    C = {(i,j,k) for i in range(16) for j in range(16) for k in range(16) if i+j+k==t and (
        (k==0 and j>0) or (k==1 and i>=2 and j>0) or
        (2<=k<=13 and (i<2 or j==0)))}
    if variant == 'orig':
        C.add((12,1,2))
    elif variant == 'apex':      # move the single Q cell to the apex
        C.add((2,1,12))
    return C

if __name__ == '__main__':
    variant = sys.argv[1]
    N = int(sys.argv[2]) if len(sys.argv) > 2 else 16
    box = set(product(range(N), repeat=3))
    log = open(f'logs_run15_{variant}_{N}.txt', 'w')
    def p(s):
        print(s, flush=True); log.write(s+'\n'); log.flush()
    res = run(box, 15, C15(variant), name=f't=15 {variant} box {N}^3', log=p)
    if res and res.get('witness'):
        side, m = res['witness'][0]
        json.dump({'side': side, 'exterior': sorted([list(a), list(b)] for a, b in m.items() if a < b)},
                  open(f'witness15_{variant}_{N}.json', 'w'))
