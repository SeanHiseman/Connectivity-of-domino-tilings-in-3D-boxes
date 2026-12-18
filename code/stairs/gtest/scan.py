import sys, io, contextlib
sys.path.insert(0, '.')
import design
from design import build, matcher, lvl
res = []
for t in range(int(sys.argv[1]), int(sys.argv[2])):
    for a in (2, 3, 4):
        for b in (1, 2, 3):
            n = t - a - b
            if n < 5:
                continue
            q = (t+1)**2//4 - (a+b)*n - 2*t + 3
            if q < 0:
                continue
            found = None
            for d1 in range(a):
                for d2 in sorted({a+1, (a+t-1-b)//2}):
                    dims = (t+2, t+2, t+2+(t % 2))
                    box, L, X, E, T, miss, adj = build(t, a, b, d1, d2, dims)
                    m = matcher(box, adj)
                    if m is None:
                        continue
                    found = (d1, d2)
                    break
                if found:
                    break
            print(t, a, b, 'q', q, 'found' if found else '-', found or '', flush=True)
            if found:
                res.append((t, a, b, found))
print(res)
