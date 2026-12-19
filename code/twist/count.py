"""Count domino tilings of an L x M x N box by a broken-profile DP."""
import sys
from functools import lru_cache

def count(L, M, N):
    n = L * M * N
    S = L * M  # frontier width
    def idx(x, y, z): return x + L * (y + M * z)
    @lru_cache(maxsize=None)
    def go(i, mask):
        # mask bit b = cell i+b already filled
        if i == n:
            return 1 if mask == 0 else 0
        if mask & 1:
            return go(i + 1, mask >> 1)
        x = i % L; y = (i // L) % M; z = i // S
        tot = 0
        if x + 1 < L and not (mask >> 1) & 1:
            tot += go(i + 1, (mask | 2) >> 1)
        if y + 1 < M and not (mask >> L) & 1:
            tot += go(i + 1, (mask | (1 << L)) >> 1)
        if z + 1 < N:
            tot += go(i + 1, (mask | (1 << S)) >> 1)
        return tot
    return go(0, 0)

if __name__ == '__main__':
    for dims in [(2,2,2),(2,2,4),(2,3,3),(2,3,4),(3,3,4),(2,4,4),(2,4,5),(2,3,6),(3,4,4),(2,4,6),(3,3,6),(2,5,6),(4,4,4),(3,4,5)]:
        print(dims, count(*dims), flush=True)
