// Second implementation of the proof of notes/EVERYBOX.md.  No code shared with flow.py, but the first 90 lines of flow.py were read before it was written.
// Takes a tiling of a box a x b x N (ab even) to one without vertical dominoes.  Every flip and trit is checked on the cells.
// Asserted on the way: Lemma 1 at every vertex used; Lemma 3 (a) loops only in the alternating pattern, (b) no site twice, (c) joined sites are consecutive, white first, d = 2;
// Lemma 4 by carrying the line out; Lemma 5 whenever a slab has no line from a black to a white vertical; section 7: a slab pair with e_z + e_(z+1) > 0 exists whenever nothing else is possible.
// usage: node flow_second.js random a b N count seed   |   node flow_second.js file tiling.txt orient [sec]   (orient: permutation of xyz, which old axis becomes x,y,z)
'use strict';
const fs = require('fs'); let sd = 1; const rnd = k => { sd ^= sd << 13; sd ^= sd >>> 17; sd ^= sd << 5; return (sd >>> 0) % k };
const ok = (c, m) => { if (!c) throw new Error('ASSERTION FAILED: ' + m) };
let a, b, N, A, p, stat;
const newStat = () => ({ flips: 0, trits: 0, pairs: 0, corner: 0, loops: 0, longest: 0, lemma5: 0 });
const cell = (t, z) => t + A * z, black = t => ((t % a + ((t / a) | 0)) & 1) == 0;
function adj(c, d) { const D = Math.abs(c - d); if (D == A) return true; if (((c / A) | 0) != ((d / A) | 0)) return false; const s = c % A, t = d % A; return D == a || (D == 1 && ((s / a) | 0) == ((t / a) | 0)) }
function join(c, d) { ok(adj(c, d), 'cells not adjacent'); p[c] = d; p[d] = c }
function flip(c, d, e, f) { // dominoes cd and ef become ce and df
  ok(p[c] == d && p[e] == f && adj(c, e) && adj(d, f) && new Set([c, d, e, f]).size == 4, 'illegal flip'); join(c, e); join(d, f); stat.flips++
}
function trit(c) { // six different cells in a closed ring, dominoes c0c1 c2c3 c4c5 become c1c2 c3c4 c5c0; they must lie in one 2x2x2 cube
  ok(new Set(c).size == 6, 'trit cells'); for (const i of [0, 2, 4]) ok(p[c[i]] == c[i + 1], 'illegal trit'); const X = c.map(q => [q % a, ((q % A) / a) | 0, (q / A) | 0]); for (let k = 0; k < 3; k++) { const v = X.map(x => x[k]); ok(Math.max(...v) - Math.min(...v) == 1, 'trit not in a cube') }
  for (const i of [1, 3, 5]) join(c[i], c[(i + 1) % 6]); stat.trits++
}
// ---- one slab: floors z, z+1.  kind: 2 covered in both floors, 1 or 0 charge; vert: vertical inside the slab
const vert = (t, z) => p[cell(t, z)] == cell(t, z + 1);
function dirs(t, z) { const r = []; for (const f of [z, z + 1]) { const q = p[cell(t, f)]; if (((q / A) | 0) == f) { const e = q - cell(t, f); r.push(e == 1 ? 0 : e == -1 ? 1 : e == a ? 2 : 3) } } return r } // 0 E, 1 W, 2 N, 3 S
const points = (d, cx, cy) => d == 0 ? cx == 1 : d == 1 ? cx == 0 : d == 2 ? cy == 1 : cy == 0;
const dv = (ds, cx, cy) => ds.reduce((s, d) => s + (points(d, cx, cy) ? 1 : 0), 0);
// faces around vertex (i,j) in cyclic order: site and which of its corners the vertex is
function faces(i, j) { const r = []; for (const [x, y, cx, cy] of [[i, j, 0, 0], [i - 1, j, 1, 0], [i - 1, j - 1, 1, 1], [i, j - 1, 0, 1]]) r.push(x >= 0 && x < a && y >= 0 && y < b ? [x + a * y, cx, cy] : null); return r }
const isBox = (i, j) => (i == 0 || i == a) && (j == 0 || j == b);
class Slab {
  constructor(z) { this.z = z; this.pair = new Map(); this.D = new Map() }
  dir(t) { let r = this.D.get(t); if (!r) this.D.set(t, r = dirs(t, this.z)); return r }
  at(i, j) { // ends at a vertex and a random non-crossing pairing: array over the four faces, partner index or -1
    const key = i + (a + 1) * j; let r = this.pair.get(key); if (r) return r;
    const F = faces(i, j), val = F.map(f => f ? (black(f[0]) ? 1 : -1) * (1 - dv(this.dir(f[0]), f[1], f[2])) : 0), sum = val.reduce((x, y) => x + y); ok(val.every(v => Math.abs(v) <= 1), 'end value');
    if (isBox(i, j)) { ok(sum == (black(F.find(f => f)[0]) ? 1 : -1), 'Lemma 1 at a box corner'); r = { F, val, mate: [-1, -1, -1, -1] }; this.pair.set(key, r); return r }
    ok(sum == 0, 'Lemma 1'); const mate = [-1, -1, -1, -1]; let left = [0, 1, 2, 3].filter(k => val[k]); while (left.length) { const c = []; for (let k = 0; k < left.length; k++) if (val[left[k]] != val[left[(k + 1) % left.length]]) c.push(k); ok(c.length, 'pairing'); const k = c[rnd(c.length)], u = left[k], v = left[(k + 1) % left.length]; mate[u] = v; mate[v] = u; left = left.filter(q => q != u && q != v) }
    r = { F, val, mate }; this.pair.set(key, r); return r
  }
  // follow the line forwards from an end. start: {t, cx, cy} (out of the black charge t through that corner) or {i, j} (white box corner)
  trace(s) { // list of [i, j, face after the vertex or -1 at a box corner]; the last face is a charge or -1
    const L = [], seen = new Map(); let i, j, from; if (s.t !== undefined) { i = s.t % a + s.cx; j = ((s.t / a) | 0) + s.cy; from = s.t } else { i = s.i; j = s.j; from = -1 }
    for (let guard = 0; ; guard++) {
      ok(guard < 40 * A, 'line too long'); const V = this.at(i, j), key = i + (a + 1) * j; let inn, out;
      if (isBox(i, j)) { if (from >= 0) { L.push([i, j, -1]); return L } out = V.F.findIndex(f => f); ok(V.val[out] == -1, 'white box corner') }
      else { inn = V.F.findIndex(f => f && f[0] == from); ok(V.val[inn] == 1, 'enters'); out = V.mate[inn]; ok(V.val[out] == -1, 'leaves') }
      if (seen.has(key)) { // Lemma 3 (a): cut the loop out by changing the pairing here
        const k = seen.get(key), o1 = V.F.findIndex(f => f && f[0] == L[k][2]), i1 = V.mate[o1]; ok(new Set([i1, o1, inn, out]).size == 4, 'four ends'); ok((i1 + 2) % 4 == inn && (o1 + 2) % 4 == out, 'loop in the forbidden pattern'); V.mate[i1] = out; V.mate[out] = i1; V.mate[inn] = o1; V.mate[o1] = inn;
        for (let q = k; q < L.length; q++)seen.delete(L[q][0] + (a + 1) * L[q][1]); L.length = k; stat.loops++
      }
      seen.set(key, L.length); const [t, cx, cy] = V.F[out]; L.push([i, j, t]); const d = this.dir(t); if (d.length < 2) return L;
      let ex = cx, ey = cy; if (d[0] == d[1]) { if (d[0] < 2) ex = 1 - cx; else ey = 1 - cy } else { ex = 1 - cx; ey = 1 - cy } ok(dv(d, cx, cy) == (black(t) ? 2 : 0) && dv(d, ex, ey) == (black(t) ? 0 : 2), 'arc'); i = t % a + ex; j = ((t / a) | 0) + ey; from = t
    }
  }
}
function checkLine(S, start, L) { // Lemma 3 (b), (c)
  const T = []; for (const [i, j, t] of L) if (t >= 0 && S.dir(t).length == 2) T.push(t); ok(new Set(T).size == T.length, 'Lemma 3 (b)'); const pos = new Map(T.map((t, k) => [t, k]));
  T.forEach((t, k) => { for (const f of [S.z, S.z + 1]) { const q = p[cell(t, f)]; if (((q / A) | 0) != f) continue; const u = q % A; if (!pos.has(u)) continue; const l = pos.get(u); ok(Math.abs(l - k) == 1, 'Lemma 3 (c): joined sites not consecutive'); const w = Math.min(k, l); ok(!black(T[w]), 'Lemma 3 (c): white first'); const [i, j] = L[w + 1]; for (const s of [T[w], T[w + 1]]) ok(dv(S.dir(s), i - s % a, j - ((s / a) | 0)) == 2, 'Lemma 3 (c): d = 2') } })
}
function other(i, j, t, u) { return faces(i, j).filter(f => f && f[0] != t && f[0] != u).map(f => f[0]) }
function step(z, i, j, t, u) { // vertical on t moves to u, both of one colour at the vertex (i,j)
  ok(vert(t, z), 'step without a vertical'); const w0 = p[cell(u, z)] % A, w1 = p[cell(u, z + 1)] % A, W = other(i, j, t, u); ok(W.includes(w0) && W.includes(w1), 'step: dominoes not in the block');
  if (w0 != w1) trit([cell(t, z), cell(t, z + 1), cell(w1, z + 1), cell(u, z + 1), cell(u, z), cell(w0, z)]);
  else { flip(cell(u, z), cell(w0, z), cell(u, z + 1), cell(w0, z + 1)); flip(cell(t, z), cell(t, z + 1), cell(w0, z), cell(w0, z + 1)) } ok(vert(u, z), 'step failed')
}
function birth(z, i, j, t, u) { // two neighbouring sites, all four dominoes in the block
  for (const f of [z, z + 1]) if (p[cell(t, f)] != cell(u, f)) flip(cell(t, f), p[cell(t, f)], cell(u, f), p[cell(u, f)]); flip(cell(t, z), cell(u, z), cell(t, z + 1), cell(u, z + 1)); ok(vert(t, z) && vert(u, z), 'birth failed')
}
function carry(z, start, L) { // Lemma 4
  const F = []; if (start.t !== undefined) F.push([null, null, start.t]); for (const l of L) if (l[2] >= 0) F.push(l); const births = [], fwd = [], bwd = [], meet = [];
  for (let k = 1; k < F.length; k++) { const t = F[k - 1][2], [i, j, u] = F[k]; (black(t) ? black(u) ? fwd : meet : black(u) ? births : bwd).push([i, j, t, u]) }
  for (const [i, j, t, u] of births) birth(z, i, j, t, u); for (const [i, j, t, u] of fwd) step(z, i, j, t, u); for (const [i, j, t, u] of bwd.reverse()) step(z, i, j, u, t);
  for (const [i, j, t, u] of meet) { ok(vert(t, z) && vert(u, z), 'meeting without verticals'); flip(cell(t, z), cell(t, z + 1), cell(u, z), cell(u, z + 1)) }
}
const verts = z => { const r = []; if (z >= 0 && z + 1 < N) for (let t = 0; t < A; t++)if (vert(t, z)) r.push(t); return r };
const countV = z => verts(z).length, sumV = () => { let s = 0; for (let z = 0; z + 1 < N; z++)s += countV(z); return s };
const boxes = () => [[0, 0], [a, 0], [0, b], [a, b]], cornerSite = (i, j) => Math.min(i, a - 1) + a * Math.min(j, b - 1);
function reduce(z, tries) { // remove pairs until no line joins two verticals (for `tries` random pairings); returns number removed
  let done = 0, from = 0;
  for (let q = 0; q < tries; q++) {
    const S = new Slab(z), M = verts(z); let kb = 0, joined = false; const order = M.filter(black), k0 = order.findIndex(t => t >= from), rot = k0 < 0 ? order : order.slice(k0).concat(order.slice(0, k0));
    loop: for (const t of rot) for (const cx of [0, 1]) for (const cy of [0, 1]) { const s = { t, cx, cy }, L = S.trace(s), e = L[L.length - 1]; if (e[2] < 0) { kb++; continue } if (vert(e[2], z)) { checkLine(S, s, L); const m = M.length; carry(z, s, L); ok(countV(z) == m - 2, 'pair not removed'); stat.pairs++; stat.longest = Math.max(stat.longest, L.length); joined = true; done++; from = t; break loop } }
    if (joined) { q = -1; continue }
    let kw = 0, hw = 0, hb = 0, H = 0; for (const [i, j] of boxes()) { const c = cornerSite(i, j), hole = S.dir(c).length < 2 && !vert(c, z); if (hole) black(c) ? hb++ : hw++; if (!black(c)) { const L = S.trace({ i, j }), e = L[L.length - 1][2]; if (e >= 0 && vert(e, z)) kw++ } }
    kb = 0; for (const t of M) if (black(t)) for (const cx of [0, 1]) for (const cy of [0, 1]) { const L = S.trace({ t, cx, cy }); if (L[L.length - 1][2] < 0) kb++ }
    for (let t = 0; t < A; t++)if (!vert(t, z)) H += 2 - S.dir(t).length; const e = 2 * M.length - H; ok(e % 2 == 0 && e <= kw - hb && e <= kb - hw, `Lemma 5: e=${e} kw=${kw} kb=${kb} hb=${hb} hw=${hw}`); stat.lemma5++
  }
  return done
}
function toCorner(z, wantBlack) { // Lemma 4 (2), (3): same number of verticals, one of them on a corner site of the colour asked for
  if (boxes().some(([i, j]) => black(cornerSite(i, j)) == wantBlack && vert(cornerSite(i, j), z))) return; const S = new Slab(z), m = countV(z);
  if (wantBlack) { for (const t of verts(z)) if (black(t)) for (const cx of [0, 1]) for (const cy of [0, 1]) { const s = { t, cx, cy }, L = S.trace(s); if (L[L.length - 1][2] < 0) { checkLine(S, s, L); carry(z, s, L); ok(countV(z) == m, 'corner step'); stat.corner++; return } } }
  else for (const [i, j] of boxes()) if (!black(cornerSite(i, j))) { const s = { i, j }, L = S.trace(s), e = L[L.length - 1][2]; if (e >= 0 && vert(e, z)) { checkLine(S, s, L); carry(z, s, L); ok(countV(z) == m, 'corner step'); stat.corner++; return } }
  ok(false, 'F2/F3: no line between the corners and the verticals')
}
function solve(log) {
  const dirty = new Uint8Array(N).fill(1), t0 = Date.now(); let last = t0;
  for (; ;) {
    let any = false; for (let z = 0; z + 1 < N; z++) if (dirty[z]) { dirty[z] = 0; const d = reduce(z, 1); if (d) { any = true; if (z) dirty[z - 1] = 1; if (z + 2 < N) dirty[z + 1] = 1 } if (log && Date.now() - last > 15000) { last = Date.now(); console.log(`  ${((last - t0) / 1000) | 0}s: ${sumV()} verticals left`) } }
    if (any) continue; const u = []; for (let z = 0; z + 1 < N; z++)u.push(countV(z)); if (u.every(x => !x)) return; const g = z => z < 0 || z > N - 2 ? 0 : u[z], e = z => 2 * g(z) - g(z - 1) - g(z + 1);
    let z = 0; while (z + 2 < N && e(z) + e(z + 1) <= 0) z++; ok(z + 2 < N, 'section 7: no pair of slabs with positive excess'); const up = e(z) == 2; ok(e(z) <= 2 && e(z + 1) <= 2 && (up || e(z + 1) == 2), 'F1'); const [s, t] = up ? [z, z + 1] : [z + 1, z];
    toCorner(s, true); if (!reduce(t, 1)) { toCorner(t, false); ok(reduce(s, 1) > 0, 'section 7: F2 contradicted') } dirty.fill(1)
  }
}
const valid = () => { for (let c = 0; c < p.length; c++) if (p[c] < 0 || p[p[c]] != c || !adj(c, p[c])) return false; return true };
function report(name, n0) { ok(valid(), 'final tiling'); ok(sumV() == 0, 'verticals left'); return `${name}: ${n0} verticals -> 0; ${stat.pairs} pairs, ${stat.corner} corner steps, ${stat.loops} loops cut, longest line ${stat.longest}, ${stat.flips} flips, ${stat.trits} trits, Lemma 5 checked ${stat.lemma5} times` }
if (process.argv[2] == 'random') {
  let cnt; [a, b, N, cnt, sd] = process.argv.slice(3, 8).map(Number); sd = (sd * 2654435761) >>> 0 || 1; A = a * b; ok(A % 2 == 0, 'ab even'); stat = newStat(); let tot = 0;
  for (let q = 0; q < cnt; q++) { // random tiling: random walk by flips and trits from the all-horizontal one, with pushes towards verticals
    p = new Int32Array(A * N); for (let z = 0; z < N; z++) for (let y = 0; y < b; y++) for (let x = 0; x < a; x++) { const t = x + a * y; p[cell(t, z)] = cell(a % 2 == 0 ? (x % 2 ? t - 1 : t + 1) : (y % 2 ? t - a : t + a), z) }
    const keep = stat; stat = newStat(); const E = [1, a, A];
    for (let it = 0; it < 60 * A * N; it++) { const c = rnd(A * N), d = p[c], s = E[rnd(3)] * (rnd(2) ? 1 : -1), e = c + s; if (e < 0 || e >= A * N || e == d || !adj(c, e)) continue; const f = p[e]; if (f == d + s && adj(d, f)) { flip(c, d, e, f); continue }
      // trit through c: ring c,d,.. in a cube
      const s2 = E[rnd(3)] * (rnd(2) ? 1 : -1), g = d + s2; if (g < 0 || g >= A * N || g == c || !adj(d, g)) continue; const h = p[g], k = p[e]; if (h == c || k == d || h == e || !adj(h, k)) continue; const R = [c, d, g, h, k, e]; if (new Set(R).size != 6) continue; const X = R.map(q => [q % a, ((q % A) / a) | 0, (q / A) | 0]); if (![0, 1, 2].every(i => { const v = X.map(x => x[i]); return Math.max(...v) - Math.min(...v) == 1 })) continue; if (new Set([Math.abs(c - d), Math.abs(g - h), Math.abs(k - e)]).size < 3 && !(a == 1)) continue; trit(R) }
    stat = keep; ok(valid(), 'start'); tot += sumV(); solve(false); ok(sumV() == 0 && valid(), 'end')
  }
  console.log(report(`${a}x${b}x${N}, ${cnt} random tilings`, tot))
} else {
  const L = (process.argv[3].endsWith('.gz') ? require('zlib').gunzipSync(fs.readFileSync(process.argv[3])).toString() : fs.readFileSync(process.argv[3], 'utf8')).trim().split(/\r?\n/), P = [...(process.argv[4] || 'xyz')].map(c => 'xyz'.indexOf(c)), d0 = L[0].replace(/^[^0-9]*/, '').trim().split(/\s+/).map(Number);
  [a, b, N] = P.map(i => d0[i]); A = a * b; ok(A % 2 == 0, 'ab even'); p = new Int32Array(A * N).fill(-1); stat = newStat(); const mn = [1e9, 1e9, 1e9]; for (let i = 1; i < L.length; i++) L[i].trim().split(/\s+/).slice(0, 3).forEach((v, k) => mn[k] = Math.min(mn[k], +v));
  for (let i = 1; i < L.length; i++) { const v = L[i].trim().split(/\s+/).map(Number); if (v.length < 4) continue; const c = [v[0] - mn[0], v[1] - mn[1], v[2] - mn[2]], e = c.slice(); e[v[3]]++; const m = q => q[P[0]] + a * (q[P[1]] + b * q[P[2]]); ok(p[m(c)] < 0 && p[m(e)] < 0, 'double cell'); p[m(c)] = m(e); p[m(e)] = m(c) }
  ok(valid(), 'file is a tiling'); const n0 = sumV(); console.log(`${process.argv[3]} as ${a}x${b}x${N}: ${n0} verticals`); const t0 = Date.now(); solve(true); console.log(report(`${a}x${b}x${N}`, n0) + `, ${((Date.now() - t0) / 1000).toFixed(0)}s`)
}
