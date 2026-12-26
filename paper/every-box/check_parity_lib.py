"""Curves made of arcs and at most one inner grid edge, and the test for the inside."""
def path(u, s, w):
    c = (s[0]+.5, s[1]+.5); g = lambda p: (p[0]+.25*(c[0]-p[0]), p[1]+.25*(c[1]-p[1]))
    return [u, g(u), g(w), w]
def mid(p): return ((p[1][0]+p[2][0])/2, (p[1][1]+p[2][1])/2)
def inside(pt, poly):
    x, y = pt[0], pt[1] + 1e-7; r = False
    for (x1, y1), (x2, y2) in zip(poly, poly[1:] + poly[:1]):
        if (y1 > y) != (y2 > y) and x < x1 + (y-y1)*(x2-x1)/(y2-y1): r = not r
    return r

def curves_of(A, a, b, rnd):
    """random simple closed curves without box corners: list of (arcs, closed by arcs?)"""
    out = {}
    for u, s, w in A: out.setdefault(u, []).append((s, w))
    corners = {(0, 0), (a, 0), (0, b), (a, b)}; curves = {}
    for u, _, _ in A:
        if u in corners: continue
        walk, seen = [], {u: 0}; v = u
        while v in out:
            s, w = rnd.choice(out[v])
            if w in corners: break
            walk.append((v, s, w))
            for q, i in seen.items():      # close up at a vertex met before, or with a grid edge to one
                edge = abs(q[0]-w[0]) + abs(q[1]-w[1]) == 1
                inner = edge and ((q[0] == w[0] and 0 < q[0] < a) or (q[1] == w[1] and 0 < q[1] < b))
                if q == w or inner and i < len(walk): curves[tuple(walk[i:]), q == w] = 1
            if w in seen: break
            seen[w] = len(walk); v = w
    return list(curves)
