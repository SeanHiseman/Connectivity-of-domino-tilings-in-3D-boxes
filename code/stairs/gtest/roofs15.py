"""Exposure analysis of the t=15 strip example: which missing cells have a roof."""
import sys
sys.path.insert(0, '.')
from itertools import product
from verify24 import neighbors

t = 15
N = 16
box = set(product(range(N), repeat=3))
C = {(i,j,k) for i,j,k in box if i+j+k==t and (
    (k==0 and j>0) or (k==1 and i>=2 and j>0) or
    (2<=k<=13 and (i<2 or j==0)) or (i,j,k)==(12,1,2))}
L = {x for x in box if sum(x)==t}
miss = L - C

def ups(r):
    return [tuple(c+(m==d) for d,c in enumerate(r)) for m in range(3)]
def downs(y):
    return [tuple(c-(m==d) for d,c in enumerate(y)) for m in range(3)]

exposed = []
for r in sorted(miss):
    roofs = [y for y in ups(r) if y in box and not any(x in C for x in downs(y) if x!=r)]
    if not roofs:
        exposed.append(r)
print('missing', len(miss), 'exposed', len(exposed))
for r in exposed:
    print(r, [(y,[x for x in downs(y) if x in C]) for y in ups(r) if y in box])
