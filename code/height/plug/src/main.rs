// Exact components of Q_n(V) = a x b x n box minus top-floor cells V, flips + trits, all V, by recursion on n.
// usage: plug a b nmax threads
use std::collections::HashMap;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::sync::Mutex;
use std::time::Instant;
struct Base { s: usize, full: usize, black: usize, edges: Vec<(usize, usize)>, cov: Vec<usize>, flips: Vec<(u64, u64)>,
    diag: Vec<(usize, usize, u64, u64, usize, usize)> }
fn base(a: usize, b: usize) -> Base {
    let s = a*b; let mut edges = vec![]; let mut id = HashMap::new();
    for y in 0..b { for x in 0..a { let p = x+a*y;
        if x+1 < a { id.insert((p, p+1), edges.len()); id.insert((p+1, p), edges.len()); edges.push((p, p+1)); }
        if y+1 < b { id.insert((p, p+a), edges.len()); id.insert((p+a, p), edges.len()); edges.push((p, p+a)); } } }
    let cov = edges.iter().map(|&(p, q)| 1 << p | 1 << q).collect();
    let black = (0..s).filter(|p| (p%a+p/a)%2 == 0).map(|p| 1usize << p).sum();
    let mut flips = vec![]; let mut diag = vec![];
    for y in 0..b-1 { for x in 0..a-1 { let p = x+a*y; let c = [p, p+1, p+1+a, p+a];
        let e = |i: usize, j: usize| id[&(i, j)];
        flips.push((1u64 << e(c[0], c[1]) | 1 << e(c[2], c[3]), 1u64 << e(c[1], c[2]) | 1 << e(c[3], c[0])));
        for i in 0..4 { let (q, r, t, p) = (c[i], c[(i+1)%4], c[(i+2)%4], c[(i+3)%4]);
            for (r, p) in [(r, p), (p, r)] { diag.push((q, t, 1u64 << e(t, r), 1u64 << e(q, r), e(t, p), e(q, p))); } } } }
    Base { s, full: (1 << s)-1, black, edges, cov, flips, diag }
}
fn matchings(b: &Base, from: usize, c: usize, m: u64, out: &mut Vec<(u32, u64)>) {
    out.push((c as u32, m));
    for k in from..b.edges.len() { if c & b.cov[k] == 0 { matchings(b, k+1, c | b.cov[k], m | 1 << k, out); } }
}
fn find(p: &mut [u32], mut x: usize) -> usize { while p[x] as usize != x { p[x] = p[p[x] as usize]; x = p[x] as usize; } x }
fn unite(p: &mut [u32], x: usize, y: usize) { let x = find(p, x); let y = find(p, y); if x < y { p[y] = x as u32 } else { p[x] = y as u32 } }
fn symmetries(a: usize, bb: usize) -> Vec<Vec<usize>> { let mut out = vec![];
    for sw in 0..(if a == bb { 2 } else { 1 }) { for fx in 0..2 { for fy in 0..2 { out.push((0..a*bb).map(|p| { let (mut x, mut y) = (p%a, p/a);
        if fx == 1 { x = a-1-x } if fy == 1 { y = bb-1-y } if sw == 1 { std::mem::swap(&mut x, &mut y) } x+a*y }).collect()); } } } out }
struct Sym { lo: Vec<Vec<usize>>, hi: Vec<Vec<usize>>, h: usize }
impl Sym { fn new(a: usize, bb: usize) -> Sym { let sy = symmetries(a, bb); let s = a*bb; let h = s/2;
        let tab = |from: usize, len: usize| sy.iter().map(|p| (0..1usize << len).map(|m| (0..len).filter(|i| m >> i & 1 == 1).map(|i| 1usize << p[from+i]).sum()).collect()).collect();
        Sym { lo: tab(0, h), hi: tab(h, s-h), h } }
    fn img(&self, i: usize, v: usize) -> usize { self.lo[i][v & ((1 << self.h)-1)] | self.hi[i][v >> self.h] }
    fn canon(&self, v: usize) -> usize { (0..self.lo.len()).map(|i| self.img(i, v)).min().unwrap() } }
struct By { off: Vec<u32>, m: Vec<u64> }
impl std::ops::Index<usize> for By { type Output = [u64]; fn index(&self, c: usize) -> &[u64] { &self.m[self.off[c] as usize..self.off[c+1] as usize] } }
struct Level { comp: Vec<u16>, add: HashMap<(usize, u16, usize), u16> }
impl Level { fn add(&self, u: usize, k: u16, e: usize, cov: usize) -> u16 { if self.comp[u ^ cov] == 1 { 0 } else { self.add[&(u, k, e)] } } }
fn show(b: &Base, a: usize, v: usize) -> String { (0..b.s).map(|p| format!("{}{}", if p > 0 && p%a == 0 { "/" } else { "" }, if v >> p & 1 == 1 { '#' } else { '.' })).collect() }
fn main() {
    let g: Vec<usize> = std::env::args().skip(1).map(|x| x.parse().unwrap()).collect();
    let (a, bb, nmax, nt) = (g[0], g[1], g[2], g[3]); let t0 = Instant::now();
    let b = base(a, bb); let by = { let mut l = vec![]; matchings(&b, 0, 0, 0, &mut l); l.sort_unstable(); let mut off = vec![0u32; b.full+2];
        for &(c, _) in &l { off[c as usize+1] += 1; } for i in 0..=b.full { off[i+1] += off[i]; } By { off, m: l.into_iter().map(|x| x.1).collect() } };
    let sym = Sym::new(a, bb); let mut lev: Option<Level> = None;
    for n in 1..=nmax {
        let comp = Mutex::new(vec![0u16; b.full+1]); let mut states = AtomicUsize::new(0); let reps = Mutex::new(HashMap::new());
        let labs: Mutex<HashMap<usize, Vec<(u64, u16, u16)>>> = Mutex::new(HashMap::new());
        let big = AtomicUsize::new(0);
        for pass in 0..2 { let next = AtomicUsize::new(0);
        let known: Vec<u16> = if pass == 1 { let mut c = comp.lock().unwrap(); for v in 0..=b.full { let w = sym.canon(v); if w != v { c[v] = c[w]; } } c.clone() } else { vec![] };
        std::thread::scope(|sc| { for _ in 0..nt { sc.spawn(|| {
            let mut off = vec![u32::MAX; b.full+1];
            let mut mycomp: Vec<(usize, u16)> = vec![]; let mut myrep: Vec<((usize, u16), (u64, u16))> = vec![];
            loop {
                let lo = next.fetch_add(256, Relaxed); if lo > b.full { break; }
                for v in lo..(lo+256).min(b.full+1) {
                    if pass == 0 { if sym.canon(v) != v { continue; } } else if known[v] < 2 || sym.canon(v) == v { continue; }
                    let rest = b.full ^ v; let mut ws: Vec<usize> = vec![]; let mut tot = 0usize;
                    let cnt = |w: usize| -> usize { match &lev { None => (w == 0) as usize, Some(l) => l.comp[w] as usize } };
                    // colour balance: Q_n(V) has equal colours
                    let (vb, vw) = ((v & b.black).count_ones() as i64, (v & !b.black).count_ones() as i64);
                    let (tb, tw) = (b.black.count_ones() as i64, b.s as i64-b.black.count_ones() as i64);
                    let need = if n%2 == 1 { tb-tw } else { 0 };
                    if vb-vw != need { continue; }
                    if lev.is_none() { if !by[rest].is_empty() { ws.push(0); off[0] = 0; tot = by[rest].len(); } }
                    else { let mut w = rest; loop {
                        let k = cnt(w); if k > 0 && !by[rest ^ w].is_empty() { off[w] = tot as u32; ws.push(w); tot += k*by[rest ^ w].len(); }
                        if w == 0 { break; } w = (w-1) & rest; } }
                    if tot == 0 { continue; }
                    big.fetch_max(tot, Relaxed); states.fetch_add(tot, Relaxed);
                    let mut p: Vec<u32> = (0..tot as u32).collect();
                    for &w in &ws { let l: &[u64] = &by[rest ^ w]; let kk = cnt(w); let o = off[w] as usize;
                        for (i, &m) in l.iter().enumerate() {
                            for &(x, y) in &b.flips { if m & x == x { let j = l.binary_search(&(m ^ x ^ y)).unwrap(); for k in 0..kk { unite(&mut p, o+i*kk+k, o+j*kk+k); } } }
                            if let Some(lv) = &lev {
                                let mut x = m; while x != 0 { let e = x.trailing_zeros() as usize; x &= x-1;
                                    let u = w | b.cov[e]; let ku = lv.comp[u] as usize;
                                    if ku > 0 { let j = by[rest ^ u].binary_search(&(m ^ 1 << e)).unwrap(); let ou = off[u] as usize;
                                        for k in 0..ku { let c = lv.add(u, k as u16, e, b.cov[e]) as usize; unite(&mut p, ou+j*ku+k, o+i*kk+c); } } }
                                for &(q, t, r, r2, e, e2) in &b.diag { if w >> q & 1 == 1 && m & r != 0 && w & b.cov[e] == 0 {
                                    let u = w | b.cov[e]; let ku = lv.comp[u] as usize; if ku == 0 { continue; }
                                    let w2 = w ^ 1 << q ^ 1 << t; let k2 = cnt(w2); let j = by[rest ^ w2].binary_search(&(m ^ r ^ r2)).unwrap();
                                    for k in 0..ku { let c = lv.add(u, k as u16, e, b.cov[e]) as usize; let c2 = lv.add(u, k as u16, e2, b.cov[e2]) as usize;
                                        unite(&mut p, o+i*kk+c, off[w2] as usize+j*k2+c2); } } }
                            } } }
                    let nc = (0..tot).filter(|&x| p[x] as usize == x).count() as u16; mycomp.push((v, nc));
                    if nc > 1 {
                        let mut ids: HashMap<usize, u16> = HashMap::new(); let mut lab: Vec<(u64, u16, u16)> = Vec::with_capacity(tot);
                        for &w in &ws { let kk = cnt(w); for (i, &m) in by[rest ^ w].iter().enumerate() { for k in 0..kk {
                            let r = find(&mut p, off[w] as usize+i*kk+k); let nn = ids.len() as u16;
                            let c = *ids.entry(r).or_insert_with(|| { myrep.push(((v, nn), (m, k as u16))); nn }); lab.push((m, k as u16, c)); } } }
                        lab.sort_unstable();
                        labs.lock().unwrap().insert(v, lab); }
                    for &w in &ws { off[w] = u32::MAX; }
                } }
            let mut c = comp.lock().unwrap(); for (v, k) in mycomp { c[v] = k; }
            reps.lock().unwrap().extend(myrep);
        }); } }); }
        let _ = states.get_mut();
        let comp = comp.into_inner().unwrap(); let rep = reps.into_inner().unwrap(); let labs = labs.into_inner().unwrap();
        let mut add = HashMap::new();
        for (&t, l) in &labs { for e in 0..b.edges.len() { if t & b.cov[e] == 0 { let u = t | b.cov[e]; for c in 0..comp[u] {
            let (m, k) = if comp[u] > 1 { rep[&(u, c)] } else { let r = b.full ^ u; // any state over a connected u
                match &lev { None => (by[r][0], 0), Some(l) => { let mut w = r; loop { if l.comp[w] > 0 && !by[r ^ w].is_empty() { break (by[r ^ w][0], 0); } assert!(w != 0); w = (w-1) & r; } } } }; add.insert((u, c, e), { let i = l.partition_point(|z| (z.0, z.1) < (m | 1 << e, k)); assert!(l[i].0 == m | 1 << e && l[i].1 == k); l[i].2 }); } } } }
        println!("   label entries {} over {} V, add entries {}", labs.values().map(|l| l.len()).sum::<usize>(), labs.len(), add.len()); drop(labs);
        let tile = comp.iter().filter(|&&x| x > 0).count(); let mut bad: Vec<usize> = (0..=b.full).filter(|&v| comp[v] > 1).collect();
        bad.sort_by_key(|v| v.count_ones());
        let bal = { let tb = b.black.count_ones() as i64; let tw = b.s as i64-tb; let need = if n%2 == 1 { tb-tw } else { 0 };
            (0..=b.full).filter(|v| (v & b.black).count_ones() as i64-(v & !b.black).count_ones() as i64 == need).count() };
        println!("{a}x{bb} n={n}: balanced V {bal}, tileable {tile}, disconnected {}, max comps {}, |V| among them {:?}, box comps {}, largest {} states {} ({:.0}s) {:?}", bad.len(), comp.iter().max().unwrap(),
            bad.first().map(|x| (x.count_ones(), bad.last().unwrap().count_ones())), comp[0], big.load(Relaxed), states.load(Relaxed), t0.elapsed().as_secs_f64(), bad.iter().take(3).map(|&v| (show(&b, a, v), comp[v])).collect::<Vec<_>>());
        if n >= 2 && tile == bal && bad.is_empty() && lev.as_ref().map_or(false, |_| true) { println!("   ALL balanced V tileable and connected at n={n}: a x b x N connected for every N >= {n} (even volume)"); break; }
        lev = Some(Level { comp, add });
    }
}
