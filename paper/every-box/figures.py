"""All figures of the paper as inline SVG. The worked example and the slab without moves come from example.py, not from hand."""
from moves import *
from example import LINE, FROZEN, all_moves

GREY, INK, FLOW, LINEC, SHADE = '#d9d9d9', '#222', '#3b6fb6', '#c0271a', '#f6e3b4'
def smooth(q, m=12):
    """points on the smooth curve through q"""
    out = []; n = len(q)
    for i in range(n - 1):
        a, b, c, e = q[max(i-1, 0)], q[i], q[i+1], q[min(i+2, n-1)]
        for t in [j/m for j in range(m)]:
            c1 = [b[k] + (c[k]-a[k])/6 for k in (0, 1)]; c2 = [c[k] - (e[k]-b[k])/6 for k in (0, 1)]
            out.append(tuple((1-t)**3*b[k] + 3*(1-t)**2*t*c1[k] + 3*(1-t)*t*t*c2[k] + t**3*c[k] for k in (0, 1)))
    return out + [q[-1]]

class Pic:
    """y points up; one unit is u pixels"""
    def __init__(s, u): s.u = u; s.o = []; s.box = [1e9, 1e9, -1e9, -1e9]; s.dx = s.dy = 0
    def P(s, p):
        x, y = (p[0] + s.dx) * s.u, -(p[1] + s.dy) * s.u
        b = s.box; b[0] = min(b[0], x); b[1] = min(b[1], y); b[2] = max(b[2], x); b[3] = max(b[3], y); return x, y
    def rect(s, x, y, w, h, fill='none', stroke=INK, sw=.8, r=0):
        a, b = s.P((x, y + h)); s.P((x + w, y))
        s.o.append(f'<rect x="{a:.1f}" y="{b:.1f}" width="{w*s.u:.1f}" height="{h*s.u:.1f}" rx="{r*s.u:.1f}" fill="{fill}" stroke="{stroke}" stroke-width="{sw}"/>')
    def path(s, pts, col=INK, sw=1.2, arrow=False, dash=None, close=False, fill='none'):
        q = [s.P(p) for p in pts]; t = 'M' + ' L'.join(f'{x:.1f} {y:.1f}' for x, y in q)
        s.o.append(f'<path d="{t}{"Z" if close else ""}" fill="{fill}" stroke="{col}" stroke-width="{sw}" stroke-linejoin="round"' + (f' stroke-dasharray="{dash}"' if dash else '') + '/>')
        if arrow: s.head(pts, col, sw, arrow if isinstance(arrow, float) else .62)
    def head(s, pts, col, sw, at):
        L = [((b[0]-a[0])**2 + (b[1]-a[1])**2)**.5 for a, b in zip(pts, pts[1:])]; d = at * sum(L)
        for (a, b), l in zip(zip(pts, pts[1:]), L):
            if d <= l or (a, b) == (pts[-2], pts[-1]): break
            d -= l
        ex, ey = (b[0]-a[0])/l, (b[1]-a[1])/l; x, y = a[0] + ex*d, a[1] + ey*d; k = (3.2 + 1.5*sw) / s.u
        q = [s.P(p) for p in ((x + ex*k*.6, y + ey*k*.6), (x - ex*k*.6 - ey*k*.5, y - ey*k*.6 + ex*k*.5), (x - ex*k*.6 + ey*k*.5, y - ey*k*.6 - ex*k*.5))]
        s.o.append('<path d="M' + ' L'.join(f'{x:.1f} {y:.1f}' for x, y in q) + f'Z" fill="{col}"/>')
    def dot(s, p, r=2.2, fill=INK, stroke='none'):
        x, y = s.P(p); s.o.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="{r}" fill="{fill}" stroke="{stroke}"/>')
    def text(s, p, t, size=9.5, it=False, col=INK, anchor='middle', bold=False):
        x, y = s.P(p); w = len(t) * size * .26; s.box[0] = min(s.box[0], x - w); s.box[2] = max(s.box[2], x + w); s.box[3] = max(s.box[3], y + size*.4); s.box[1] = min(s.box[1], y - size*.5)
        sub = t.split('_')
        if len(sub) > 1: t = sub[0] + f'<tspan font-size="{size*.72:.1f}" dy="{size*.22:.1f}">{sub[1]}</tspan>'
        s.o.append(f'<text x="{x:.1f}" y="{y+size*.33:.1f}" font-size="{size}" text-anchor="{anchor}" fill="{col}"' + (' font-style="italic"' if it else '') + (' font-weight="bold"' if bold else '') + f'>{t}</text>')
    def svg(s, pad=4):
        a, b, c, d = s.box; w, h = c - a + 2*pad, d - b + 2*pad
        return f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="{a-pad:.1f} {b-pad:.1f} {w:.1f} {h:.1f}" width="{w:.0f}" height="{h:.0f}" font-family="KaTeX_Main, Times New Roman, serif">' + ''.join(s.o) + '</svg>'

def board(p, a, b, x0=0, y0=0):
    p.dx, p.dy = x0, y0
    for s in sites(a, b): p.rect(s[0], s[1], 1, 1, GREY if black(s) else '#fff', '#aaa', .5)
    p.rect(0, 0, a, b, sw=1)
def floor(p, F, z, a, b, x0, y0, mark=()):
    board(p, a, b, x0, y0)
    for s in sites(a, b):
        t = F[z][s]; c = (s[0] + .5, s[1] + .5)
        if t == 'V': p.dot(c, .27*p.u, '#fff', INK); p.dot(c, .15*p.u)
        elif t == 'O': p.path([(c[0]-.2, c[1]-.2), (c[0]+.2, c[1]+.2)], sw=1.3); p.path([(c[0]-.2, c[1]+.2), (c[0]+.2, c[1]-.2)], sw=1.3)
        elif s < t:
            col = LINEC if s in mark or t in mark else INK
            p.rect(s[0]+.14, s[1]+.14, t[0]-s[0]+.72, t[1]-s[1]+.72, '#fff', col, 1.6 if col == LINEC else 1.1, .16)

def curve(u, s, w):
    """an arc in the site s, drawn slightly inside"""
    c = (s[0]+.5, s[1]+.5)
    if u[0] != w[0] and u[1] != w[1]: return [u, w]
    g = lambda p: (p[0]+.3*(c[0]-p[0]), p[1]+.3*(c[1]-p[1])); return [u, g(u), g(w), w]

def flow(p, F, a, b, x0, y0, L=None):
    board(p, a, b, x0, y0); A, H = arcs(F, a, b); used, half = set(), set()
    if L:
        f, vs = L
        used = {(vs[i-1], f[i], vs[i]) for i in range(1, len(f)-1)}; half = {(vs[0], f[0]), (vs[-1], f[-1])}
    for big in (0, 1):
        for u, s, w in A:
            if ((u, s, w) in used) == bool(big): p.path(curve(u, s, w), LINEC if big else FLOW, 2.4 if big else 1, True)
        for v, s, k in H:
            if ((v, s) in half) == bool(big):
                c = (s[0]+.5, s[1]+.5); p.path([c, v] if k == 1 else [v, c], LINEC if big else FLOW, 2.4 if big else 1, .6)
    for s in sites(a, b):
        if charge(F, s): p.dot((s[0]+.5, s[1]+.5), .13*p.u if F[0][s] == 'V' else .08*p.u)
    for i in range(a+1):
        for j in range(b+1): p.dot((i, j), 1.5)

def fig_ends():
    p = Pic(40)
    for k, (col, d_, out, cap) in enumerate((('b', 0, 1, 'enters v'), ('b', 2, 0, 'leaves v'), ('w', 0, 0, 'leaves v'), ('w', 2, 1, 'enters v'))):
        p.dx, p.dy = 1.75*k, 0; p.rect(0, 0, 1, 1, GREY if col == 'b' else '#fff'); q = [(.42, .42), (1, 1)]
        p.path(q if out else q[::-1], FLOW, 1.6, .55); p.dot((1, 1), 2.6)
        p.text((1.13, 1.12), 'v', 10, True); p.text((.24, .24), 't', 10, True); p.text((.5, -.24), f'd = {d_}', 9.5); p.text((.5, -.53), cap, 9)
    p.dx, p.dy = 7.6, -.45
    for i, s in enumerate(((0, 0), (1, 0), (1, 1), (0, 1))):
        p.rect(s[0], s[1], 1, 1, GREY if black(s) else '#fff')
    c = (1, 1)
    for (x, y), out in (((.5, .5), 1), ((1.5, .5), 0), ((1.5, 1.5), 1), ((.5, 1.5), 0)):
        p.path([(x, y), c] if out else [c, (x, y)], FLOW, 1.6, .5)
    for X, Y, X2, Y2 in ((.62, .38, 1.38, .38), (.62, 1.62, 1.38, 1.62)):
        p.path(smooth([(X, Y), (1, Y + (.12 if Y < 1 else -.12)), (X2, Y2)]), LINEC, 1.5, dash='3 2')
    p.dot(c, 2.6)
    return p.svg()

def fig_sites():
    p = Pic(46); E, N, W = (1, 0), (0, 1), (-1, 0)
    kinds = [('turn', (E, N), {(1, 1): 2, (1, 0): 1, (0, 1): 1, (0, 0): 0}), ('stack', (E, E), {(1, 1): 2, (1, 0): 2, (0, 1): 0, (0, 0): 0}), ('opposite', (E, W), {(1, 1): 1, (1, 0): 1, (0, 1): 1, (0, 0): 1}),
             ('vertical, or hole on both floors', (None, None), dict.fromkeys([(0, 0), (1, 0), (0, 1), (1, 1)], 0)), ('hole on one floor', (E, None), {(1, 1): 1, (1, 0): 1, (0, 1): 0, (0, 0): 0})]
    for k, (name, D, dv) in enumerate(kinds):
        p.dx, p.dy = 2.45*k, 0; p.rect(0, 0, 1, 1, GREY)
        for z, t in enumerate(D):
            if t:
                off = (.09 if z else -.09) if D[0] == D[1] else 0; n = (abs(t[1])*off, abs(t[0])*off)
                p.path([(.5 + n[0], .5 + n[1]), (.5 + .82*t[0] + n[0], .5 + .82*t[1] + n[1])], '#777', 3.2, dash='3.5 2.2' if z else None)
        lo, hi = [v for v in dv if dv[v] == 0], [v for v in dv if dv[v] == 2]
        if name == 'turn': p.path([(1, 1), (0, 0)], FLOW, 1.8, .72)
        elif name == 'stack':
            for y in (0, 1): p.path(curve((1, y), (0, 0), (0, y)), FLOW, 1.8, .6)
        elif lo:
            for v in lo: p.path([(.5, .5), v], FLOW, 1.8, .6)
        if name[0] in 'vh': p.dot((.5, .5), 4)
        for v, x in dv.items(): p.dot(v, 2); p.text((v[0] + (.15 if v[0] else -.15), v[1] + (.13 if v[1] else -.13)), str(x), 9.5)
        words = [name] if len(name) < 20 else ['vertical, or hole', 'on both floors']
        for i, w in enumerate(words): p.text((.5, -.42 - .24*i), w, 9)
    return p.svg()

def fig_loop():
    p = Pic(34); v = (0, 0); a, b = (-1.3, -.75), (-1.3, .75)
    loop = [v, (.55, .75), (1.5, 1.05), (2.25, .3), (2.1, -.65), (1.2, -1.0), (.5, -.7), v]
    for k in (0, 1, 2):
        p.dx, p.dy = 5.1*k, 0
        if k < 2:
            p.path(smooth(loop), FLOW, 1.8, .35, fill=SHADE); p.path([a, v], LINEC, 1.8, .5)
            p.text((-1.3, -1.05), 'in_1', 10, True); p.text((.35, 1.05), 'out_1', 10, True); p.text((.3, -1.05), 'in_2', 10, True)
        if k == 0:
            p.path(smooth([v, (.7, .04), (1.35, .1)]), LINEC, 1.8, .7); p.text((1.68, .12), 'out_2', 10, True)
        elif k == 1:
            p.path([v, b], LINEC, 1.8, .6); p.text((-1.3, 1.05), 'out_2', 10, True)
        else:
            p.path(smooth([(.17, 0)] + [(x+.14, y) for x, y in loop[1:-1]] + [(.17, 0)]), FLOW, 1.8, .35)
            p.path([a, (-.14, 0), b], LINEC, 1.8, .8)
        p.text(((-.14, .3), (-.34, 0), (0, .32))[k], 'v', 10, True); p.dot(v, 2.6)
        p.text((.6, -1.65), ('impossible: one end inside', 'the other case', 'its loop is cut off')[k], 9.5)
    return p.svg()

def fig_gamma():
    p = Pic(50); P, Q = (0, 0), (0, 1)
    for k in (0, 1):
        p.dx, p.dy = 5.6*k, 0
        if k == 0:
            first, last = curve(P, (-1, 0), (-1, 0)), [(1, 2), Q]
            far = smooth([(-1, 0), (-1.3, -.6), (-.6, -1.2), (.8, -1.25), (1.8, -.7), (2.1, .4), (1.8, 1.55), (1, 2)])
        else:
            first, last = [P, (-1, -1)], curve((1, 1), (0, 0), Q)
            far = smooth([(-1, -1), (-.75, -1.35), (.4, -1.35), (1.5, -1.0), (2.05, 0), (1.8, .95), (1.4, 1.2), (1, 1)])
        p.path(first + far + last + [P], 'none', 0, close=True, fill=SHADE)
        p.rect(-1, 0, 1, 1, GREY, '#888'); p.rect(0, 0, 1, 1, 'none', '#888')
        p.path([P, Q], INK, 3); p.path(first, FLOW, 2, .55); p.path(last, FLOW, 2, .5); p.path(far, FLOW, 1.4, dash='4 3')
        if k == 0:
            p.path([(1, -1), P], LINEC, 2, .5); p.path(curve(Q, (-1, 0), (-1, 1)), LINEC, 2, .55)
            ip, oq, op, iq, tp, tq, tg = (.72, -.45), (-.5, 1.16), (-.5, -.15), (.38, 1.62), (.02, -.24), (-.14, 1.18), (.12, .5)
        else:
            p.path(curve((1, 0), (0, 0), P), LINEC, 2, .5); p.path([Q, (-1, 2)], LINEC, 2, .55)
            ip, oq, op, iq, tp, tq, tg = (.5, -.15), (-.33, 1.6), (-.33, -.6), (.5, 1.15), (.1, -.22), (.1, 1.2), (-.12, .5)
        for q, t in ((ip, 'i_p'), (oq, 'o_q'), (op, 'o_p'), (iq, 'i_q')): p.text(q, t, 11, True, LINEC if t in ('i_p', 'o_q') else FLOW)
        p.dot(P, 2.8); p.dot(Q, 2.8); p.text(tp, 'p', 11, True); p.text(tq, 'q', 11, True)
        p.text((-.62, .5), 'b', 11, True); p.text((.62, .5), 'w', 11, True); p.text(tg, 'g', 11, True)
        p.text((2.12, 1.5) if k == 0 else (2.12, .95), 'Γ', 11.5, False, FLOW)
    return p.svg()

def fig_moves():
    p = Pic(18); U = lambda x, y: (x, y)
    # block with sites A=(0,0) black, B=(1,0) white, C=(1,1) black, D=(0,1) white
    A, B, C, D_ = (0, 0), (1, 0), (1, 1), (0, 1)
    V = 'V'
    def F(z0, z1): return [z0, z1]
    def m(*e):
        r = {}
        for x in e:
            if len(x) == 1: r[x[0]] = 'V'
            else: r[x[0]] = x[1]; r[x[1]] = x[0]
        return r
    def draw(z, x0, y0):
        p.dx, p.dy = x0, y0
        for s in (A, B, C, D_): p.rect(s[0], s[1], 1, 1, GREY if black(s) else '#fff', '#aaa', .5)
        p.rect(0, 0, 2, 2, sw=1)
        for s, t in z.items():
            c = (s[0]+.5, s[1]+.5)
            if t == 'V': p.dot(c, .27*p.u, '#fff', INK); p.dot(c, .15*p.u)
            elif s < t: p.rect(s[0]+.14, s[1]+.14, t[0]-s[0]+.72, t[1]-s[1]+.72, '#fff', INK, 1.1, .16)
        p.dot((1, 1), 2, LINEC)
    def lab(names, x0, y0):
        p.dx, p.dy = x0, y0
        for s, t in names.items(): p.text((s[0] + (-.36 if s[0] == 0 else 1.4), s[1] + .5), t, 9.5, True)
    rows = [('step, a trit', {A: 't', C: 't′', B: 'u', D_: 'u′'}, [F(m((A,), (B, C)), m((A,), (D_, C))), F(m((C,), (A, B)), m((C,), (A, D_)))]),
            ('step, two flips', {A: 't', C: 't′', B: 'u'}, [F(m((A,), (B, C)), m((A,), (B, C))), F(m((A,), (B,), (C,)), m((A,), (B,), (C,))), F(m((C,), (A, B)), m((C,), (A, B)))]),
            ('birth', {A: 't′', B: 't', C: 's', D_: 'u'}, [F(m((A, D_), (B, C)), m((A, B),)), F(m((A, B), (D_, C)), m((A, B),)), F(m((A,), (B,), (D_, C)), m((A,), (B,)))]),
            ('meeting', {A: 't', B: 't′'}, [F(m((A,), (B,)), m((A,), (B,))), F(m((A, B)), m((A, B)))])]
    pos = [(0, 0), (13.4, 0), (0, -4), (20.2, -4)]
    for (name, names, st), (X, Y) in zip(rows, pos):
        lab(names, X, Y)
        for i, f in enumerate(st):
            draw(f[0], X + i*6.7, Y); draw(f[1], X + i*6.7 + 2.9, Y)
            if i: p.dx, p.dy = X + i*6.7, Y; p.path([(-1.4, 1), (-.4, 1)], INK, 1.3); p.head([(-1.4, 1), (-.4, 1)], INK, 1.3, .95)
        p.dx, p.dy = X, Y; p.text((2.45, 2.5), name, 10)
    return p.svg()

def fig_line():
    a, b, F = LINE; f = None
    for seed in range(200):
        for S_, T, g, vs in lines(F, a, b, pairing(F, a, b, random.Random(seed))):
            if g[0] == (1, 3) and g[-1] == (0, 1) and len(g) == 6: f, w = g, vs; break
        if f: break
    R = carry(F, f); stages = [F] + [x[2] for x in R.log]; assert [k for k, _, _ in R.log] == ['flip', 'trit', 'trit', 'flip', 'flip']
    p = Pic(19); on = set(f)
    p2 = Pic(42); flow(p2, F, a, b, 0, 0, (f, w))
    for i, s in enumerate(f):
        dx, dy = {0: (0, .33), 1: (-.2, -.2), 2: (-.22, .22), 3: (0, 0), 4: (0, 0), 5: (0, .33)}[i]
        p2.text((s[0]+.5+dx, s[1]+.5+dy), f't_{i}', 11, True, LINEC)
    caps = ['start', 'after the birth', 'after the steps', 'after the meetings']
    for n, (i, cap) in enumerate(zip((0, 1, 3, 5), caps)):
        X, Y = (n % 2)*10.6, -(n // 2)*5.35
        floor(p, stages[i], 0, a, b, X, Y, on if n == 0 else ()); floor(p, stages[i], 1, a, b, X + 4.5, Y, on if n == 0 else ())
        p.dx, p.dy = X, Y; p.text((4.25, -.5), cap, 9.5)
    return p2.svg(), p.svg()

def fig_frozen():
    a, b, F = FROZEN; p = Pic(20); assert not all_moves(F, a, b)
    floor(p, F, 0, a, b, 0, 0); floor(p, F, 1, a, b, 3.7, 0); return p.svg()

def fig_stairs():
    p = Pic(23)
    for x in range(8):
        for y in range(4): p.rect(x, y, 1, 1, GREY if (x+y) % 2 == 0 else '#fff', '#bbb', .5)
    p.rect(0, 0, 8, 4, sw=1)
    for (x, y, w, h, t) in ((0, 0, 2, 1, ''), (2, 0, 1, 2, 'V_0'), (3, 0, 2, 1, 'H_0'), (3, 1, 1, 2, 'V_1'), (4, 1, 2, 1, 'H_1'), (4, 2, 2, 1, '')):
        new = (x, y, w) == (4, 2, 2)
        p.rect(x+.12, y+.12, w-.24, h-.24, '#fff', LINEC if new else INK, 1.7 if new else 1.1, .16)
        if t: p.text((x + w/2, y + h/2), t, 9.5, True)
    return p.svg()

if __name__ == '__main__':
    import sys
    l1, l2 = fig_line()
    H = {'ends': fig_ends(), 'sites': fig_sites(), 'loop': fig_loop(), 'gamma': fig_gamma(), 'moves': fig_moves(), 'line1': l1, 'line2': l2, 'frozen': fig_frozen(), 'stairs': fig_stairs()}
    open(sys.argv[1], 'w', encoding='utf-8').write('<meta charset="utf-8"><body style="margin:12px;background:#fff">' + ''.join(f'<div style="margin:10px 0"><small>{k}</small><br>{v}</div>' for k, v in H.items()))
