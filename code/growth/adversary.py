"""Search for windows where (Phi, jewels) is hard to raise, by annealing on the depth.

Reported: how many different accepted classes had each depth. A deeper class has lower energy and is
always accepted, so the largest key is the largest depth met. None: no walk at all raises the pair.
-d: more than d moves needed, search cut off.

usage: python -B adversary.py AxB seconds seed        windows with e > 0
       python -B adversary.py AxB seconds seed -      windows with e <= 0, for calibration
Counts depend on the speed of the machine.
"""
import random, sys, time
from math import exp
from classes import Classes
from growth import grow
from rule import size


def cancels(B, t):
    return B.reach(t[0], B.avail(t[0], t[1]) & B.avail(t[0], t[3]))[0]


def moves(B, t):
    """Windows one move away, crossings kept in number."""
    M, I, O, J, P = t
    for _, x, y in B.slab_moves(M, I, O): yield M, x, y, J, P
    for _, x, y in B.slab_moves(M, J, P): yield M, I, O, x, y
    for m, x, y in B.hops(M, I, J): yield m, x, O, y, P


def random_window(B, rng):
    """Random positive stuck window with few crossings."""
    while True:
        M = 0
        sites = list(range(B.s))
        rng.shuffle(sites)
        for p in sites[:rng.randint(2, 5)]:
            if not B.adj[p] & M:
                M |= 1 << p
        if not (M & B.black and M & ~B.black):
            continue
        def rand_match(region, stop):
            E, left = 0, region
            ks = list(range(len(B.edges)))
            rng.shuffle(ks)
            for k in ks:
                if B.cov[k] & left == B.cov[k] and rng.random() > stop:
                    E |= 1 << k
                    left ^= B.cov[k]
            return E
        I = rand_match(B.full & ~M, .4)
        J = rand_match(B.full & ~M, .4)
        O = rand_match(M | B.cover(I), .0)
        P = rand_match(M | B.cover(J), .0)
        t = M, I, O, J, P
        if excess(t) > 0 and not cancels(B, t):
            return t


def excess(t):
    return size(t[2])+size(t[4])-size(t[1])-size(t[3])


def mutate(B, t, rng):
    M, I, O, J, P = t
    for _ in range(rng.randint(1, 3)):
        r = rng.random()
        if r < .35:
            ms = list(moves(B, (M, I, O, J, P)))
            if ms:
                M, I, O, J, P = rng.choice(ms)
        elif r < .5:                               # toggle a crossing
            p = rng.randrange(B.s)
            c = 1 << p
            if M & c:
                M ^= c
            elif not B.adj[p] & M:
                M |= c
                for q, k in B.nb[p]:
                    I &= ~(1 << k)
                    J &= ~(1 << k)
        else:                                      # put or remove one edge on some floor
            z = rng.randrange(4)
            k = rng.randrange(len(B.edges))
            E = [I, J, O, P][z]
            if E >> k & 1:
                E ^= 1 << k
            else:
                p, q = B.edges[k]
                if z < 2 and M & B.cov[k]:
                    continue
                for s in (p, q):
                    for _, j in B.nb[s]:
                        E &= ~(1 << j)
                E |= 1 << k
            if z == 0: I = E
            elif z == 1: J = E
            elif z == 2: O = E
            else: P = E
        # exterior edges must stay over covered or crossing sites
        for z in (0, 1):
            R = M | B.cover(I if z == 0 else J)
            E = O if z == 0 else P
            for k, c in enumerate(B.cov):
                if E >> k & 1 and c & ~R:
                    E ^= 1 << k
            if z == 0: O = E
            else: P = E
    return M, I, O, J, P


def adversary(a, b, secs, seed, sign='+'):
    rng = random.Random(seed)
    K = Classes(a, b)
    B = K.B
    def energy(t):
        c = K.canon(t)
        if K.phi(c[0], c[1], c[3]) == 10**6:
            return None
        d, n = grow(K, c)
        return (-1000, d) if d is None else (-10*abs(d)-5, d) if d < 0 else (-10*d+min(9, n if d == 1 else .5*n), d)
    t0 = time.time()
    best, n = {}, 0
    while time.time()-t0 < secs:
        t = random_window(B, rng)
        if sign == '-':
            t = t[0], t[1], 0, t[3], 0
        r = energy(t)
        if r is None:
            continue
        e = r[0]
        T, stale = 3., 0
        while time.time()-t0 < secs and stale < 500 and e > -1000:
            u = mutate(B, t, rng)
            r = energy(u) if u != t and (excess(u) > 0) == (sign == '+') else None
            if r is None:
                stale += 1
                continue
            n += 1
            if r[0] <= e or rng.random() < exp((e-r[0])/T):
                stale = 0 if r[0] < e else stale+1
                t, e = u, r[0]
                best.setdefault(str(r[1]), {})[K.canon(t)] = e
            else:
                stale += 1
            T = max(.3, T*.997)
        K.trim()
    print(f'{a}x{b} seed {seed} sign {sign} evaluated {n} classes by depth for (Phi, jewels)',
          {d: len(v) for d, v in sorted(best.items())}, flush=True)


if __name__ == '__main__':
    a, b = map(int, sys.argv[1].split('x'))
    adversary(a, b, float(sys.argv[2]), int(sys.argv[3]), *sys.argv[4:])
