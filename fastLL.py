# Fast exhaustive test of the steep-edge conjecture, straight from class states.
# A steep edge is a witness iff both of its sides are good (a side at the wall is good); the side
# criteria are Proposition 11, checked against brute force in sidecrit.py and sidecrit2.py.
# usage: python fastLL.py L M
import sys
from collections import Counter
from classenum import enum_classes, DX

def make_checker(L, M):
    def dirs(st):
        if st[0] == 'C': return (st[1], st[2], st[3])
        if st[0] == 'U': return (st[1], None, None)
        return (None, None, st[1])
    def step(k, d):
        x, y = k % L + DX[d][0], k // L + DX[d][1]
        return x + L * y if 0 <= x < L and 0 <= y < M else None
    def check(state):
        D = [dirs(st) for st in state]
        T = [st[0] for st in state]
        def partner(k, z):
            d = D[k][z]
            return None if d is None else step(k, d)
        def spart(k):   # strand partner of a noncentral site
            return partner(k, 0) if T[k] == 'U' else partner(k, 2)
        def free(k):
            return T[k] != 'C' and T[spart(k)] != 'C'
        def able(k, ty):
            return T[k] == ty or (T[k] != 'C' and free(k))
        def side_good(s, s2, t, t2):
            if T[t] == 'C' and T[t2] == 'C' and partner(t, 1) == t2: return True
            if T[t] != 'C' and T[t2] != 'C':
                if spart(t) == t2: return True
                if (able(t, 'U') and able(t2, 'U')) or (able(t, 'W') and able(t2, 'W')): return True
            A, B = partner(s, 0) == t, partner(s, 2) == t
            A2, B2 = partner(s2, 0) == t2, partner(s2, 2) == t2
            if (A and A2) or (B and B2): return True
            return (A and able(t2, 'W')) or (A2 and able(t, 'W')) or (B and able(t2, 'U')) or (B2 and able(t, 'U'))
        def side_good2(s, t, s2, t2):
            mid_s = T[s] == 'C' and partner(s, 1) == s2
            mid_t = T[t] == 'C' and partner(t, 1) == t2
            if mid_s and mid_t: return True
            if partner(s2, 0) == t2 or partner(s2, 2) == t2: return True
            if T[s2] != 'C' and T[t2] != 'C':
                if spart(s2) == t2 or (able(s2, 'U') and able(t2, 'U')) or (able(s2, 'W') and able(t2, 'W')): return True
            return (mid_t and T[s2] != 'C') or (mid_s and T[t2] != 'C')
        n2w = 0
        for s in range(L * M):
            if T[s] != 'C' or D[s][0] != D[s][2]: continue
            t = partner(s, 0)
            if t < s: continue
            d = D[s][0]
            ok = True
            for e in ((d + 1) % 4, (d + 3) % 4):
                s2, t2 = step(s, e), step(t, e)
                if s2 is None: continue
                if not side_good2(s, t, s2, t2): ok = False; break
            n2w += ok
        nf = nw = nbad = ntwo = 0
        for s in range(L * M):
            if T[s] != 'C': continue
            s2 = partner(s, 1)
            if s2 < s: continue
            nf += 1
            d = D[s][1]
            bad = 0
            for e in ((d + 1) % 4, (d + 3) % 4):
                t, t2 = step(s, e), step(s2, e)
                if t is None: continue
                if not side_good(s, s2, t, t2): bad += 1
            nbad += bad
            nw += bad == 0
            ntwo += bad == 2
        return nf, nw, nbad, ntwo, n2w
    return check

def main():
    L, M = int(sys.argv[1]), int(sys.argv[2])
    check = make_checker(L, M)
    st = Counter()
    ex = []
    def cb(state):
        st['classes'] += 1
        nf, nw, nbad, ntwo, n2w = check(state)
        if nf == 0: st['planar'] += 1; return
        if nw: st['witness'] += 1
        elif n2w: st['no middle-floor witness, witness at an edge with m=2'] += 1
        else:
            allc = all(x[0] == 'C' for x in state)
            st['no witness at all, all central' if allc else 'NO WITNESS AT ALL, HAS A NONCENTRAL SITE'] += 1
            if not allc and len(ex) < 5: ex.append(list(state))
        if nbad < nf: st['bad sides < M1 edges'] += 1
        if st['classes'] % 1000000 == 0: print(dict(st), flush=True)
    enum_classes(L, M, cb)
    print(L, M, dict(st))
    for e in ex: print("EX", e)

if __name__ == "__main__":
    main()
