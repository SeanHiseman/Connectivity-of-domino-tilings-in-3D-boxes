# Staircase regions ("filters") W of a box: if x is in W and x+e_m is in the box, then x+e_m is in W.  Level of a cell: x+y+z.
# Shared tools: random matchings, filters, the local options at a lowest cell.  Definitions and proofs: STAIRS.md.
import random
E = ((1, 0, 0), (0, 1, 0), (0, 0, 1)); D6 = E+tuple(tuple(-v for v in e) for e in E)
def add(a, b): return a[0]+b[0], a[1]+b[1], a[2]+b[2]
def box(L, M, N): return {(x, y, z) for x in range(L) for y in range(M) for z in range(N)}
def match(W, rnd, mate=None, allowed=None):
    """a perfect matching (domino tiling) of the cell set W as a dict, or None.  mate: partial matching to start from.
    allowed: {cell: set of partners} restricts the partners of these cells"""
    mate = dict(mate or {}); allowed = allowed or {}
    if 2*sum(1 for c in W if sum(c) % 2 == 0) != len(W): return None
    ok = lambda a, b: (a not in allowed or b in allowed[a]) and (b not in allowed or a in allowed[b])
    free = [c for c in W if sum(c) % 2 == 0 and c not in mate]; rnd.shuffle(free)
    for c in free:
        prev = {}; todo = [c]; end = None
        for a in todo:
            nb = [add(a, e) for e in D6]; rnd.shuffle(nb)
            for w in nb:
                if w in W and w not in prev and ok(a, w):
                    prev[w] = a
                    if w not in mate: end = w; break
                    todo.append(mate[w])
            if end: break
        if not end: return None
        w = end
        while True:
            a = prev[w]; nxt = mate.get(a); mate[a] = w; mate[w] = a
            if a == c: break
            w = nxt
    return mate
def has(W, T, pairs, rnd, allowed=None):
    """is there a tiling of W (with the allowed partners) containing the dominoes `pairs`?  T: any tiling, used as a start"""
    V = set(W)
    for a, b in pairs:
        if a not in V or b not in V: return False
        V -= {a, b}
    return match(V, rnd, {a: b for a, b in T.items() if a in V and b in V}, allowed) is not None
def random_filter(B, rnd, depth=10, extra=(1, 1, 1, 2, 3, 5)):
    """the box minus a random ideal that contains all cells below a random level"""
    top = max(map(sum, B)); s = rnd.randrange(max(0, top-depth), top); I = {x for x in B if sum(x) < s}; p = rnd.random()
    for t in range(s, s+rnd.choice(extra)):
        for x in [x for x in B if sum(x) == t]:
            if all(min(q) < 0 or q in I for q in [add(x, tuple(-v for v in e)) for e in E]) and rnd.random() < p: I.add(x)
    return B-I
def options(W, T, c, i, j, rnd, allowed=None):
    """the first of the links (a), (b), (d), (c) of the Local Lemma that exists between c -> c+e_i and c -> c+e_j"""
    k = 3-i-j; d, g, f = add(c, E[i]), add(c, E[j]), add(c, E[k]); p, b, h = add(d, E[j]), add(d, E[k]), add(g, E[k]); r = add(p, E[k])
    if has(W, T, [(c, d), (g, p)], rnd, allowed): return 'a'
    if has(W, T, [(c, d), (g, h), (b, r)], rnd, allowed): return 'b'
    l = add(p, D6[3+k]); u, v = add(l, D6[3+j]), add(l, D6[3+i])
    if has(W, T, [(c, d), (u, l), (v, g)], rnd, allowed): return 'd'
    if has(W, T, [(c, d), (f, b)], rnd, allowed) and has(W, T, [(c, g), (f, h)], rnd, allowed): return 'c'
    return None
