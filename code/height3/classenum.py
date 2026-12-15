# Enumerate height classes of L x M x 3 directly: one canonical clean tiling per class,
# namely the clean tiling in which every single-edge strand lies on floor 0.
# Site states:  ('C', d0, d1, d2) middle cell horizontal, d1 != d0, d1 != d2;
#               ('U', d0) vertical domino on floors 1-2;  ('W', d2) vertical domino on floors 0-1.
# Directions: 0=E, 1=N, 2=W, 3=S.
import sys
DX = ((1, 0), (0, 1), (-1, 0), (0, -1))

def enum_classes(L, M, callback):
    n = L * M
    state = [None] * n
    # dirs[s][z] = direction of the horizontal cell of s on floor z, or None
    def dirs(st):
        if st[0] == 'C': return (st[1], st[2], st[3])
        if st[0] == 'U': return (st[1], None, None)
        return (None, None, st[1])
    def options(x, y):
        # demands from processed neighbours W (dir 2) and S (dir 3)
        need = [None, None, None]   # per floor: required direction (2 or 3) or 'free'
        forbid = [set(), set(), set()]
        for d, (dx, dy) in ((2, DX[2]), (3, DX[3])):
            a, b = x + dx, y + dy
            if a < 0 or b < 0:
                for z in range(3): forbid[z].add(d)
                continue
            nd = dirs(state[a + L * b])
            back = (d + 2) % 4
            for z in range(3):
                if nd[z] == back:
                    if need[z] is not None: return []
                    need[z] = d
                else:
                    forbid[z].add(d)
        if x == L - 1:
            for z in range(3): forbid[z].add(0)
        if y == M - 1:
            for z in range(3): forbid[z].add(1)
        def cand(z):
            if need[z] is not None: return [need[z]]
            return [d for d in (0, 1) if d not in forbid[z]]
        out = []
        # C
        for d0 in cand(0):
            for d1 in cand(1):
                if d1 == d0: continue
                for d2 in cand(2):
                    if d2 == d1: continue
                    out.append(('C', d0, d1, d2))
        if need[1] is None and need[2] is None:
            for d0 in cand(0): out.append(('U', d0))
        if need[0] is None and need[1] is None:
            for d2 in cand(2): out.append(('W', d2))
        return out
    def canon_ok(x, y, st):
        # reject a W-W single strand (its canonical position is floor 0)
        if st[0] != 'W' or st[1] not in (2, 3): return True
        dx, dy = DX[st[1]]
        o = state[(x + dx) + L * (y + dy)]
        return o[0] != 'W'
    def rec(k):
        if k == n:
            callback(state); return
        x, y = k % L, k // L
        for st in options(x, y):
            if not canon_ok(x, y, st): continue
            state[k] = st
            rec(k + 1)
        state[k] = None
    rec(0)

def to_tiling(L, M, state):
    idx = lambda x, y, z: x + L * (y + M * z)
    p = [-1] * (L * M * 3)
    for k, st in enumerate(state):
        x, y = k % L, k // L
        if st[0] == 'C': ds = (st[1], st[2], st[3])
        elif st[0] == 'U':
            ds = (st[1], None, None); p[idx(x, y, 1)] = idx(x, y, 2); p[idx(x, y, 2)] = idx(x, y, 1)
        else:
            ds = (None, None, st[1]); p[idx(x, y, 0)] = idx(x, y, 1); p[idx(x, y, 1)] = idx(x, y, 0)
        for z in range(3):
            if ds[z] is not None:
                dx, dy = DX[ds[z]]
                p[idx(x, y, z)] = idx(x + dx, y + dy, z)
    return p

if __name__ == "__main__":
    L, M = int(sys.argv[1]), int(sys.argv[2])
    cnt = [0]
    def cb(state): cnt[0] += 1
    enum_classes(L, M, cb)
    print(L, M, "classes", cnt[0])
