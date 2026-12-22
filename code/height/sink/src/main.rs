// Second check of good heights.  usage: sink a b nmax threads
// Q_n(V) = a x b x n box without the top-floor cells over V.  A tiling is a matching P of top-floor dominoes, verticals over
// W = V^c - cov(P), and a tiling of Q_{n-1}(W).  Classes are joined only by moves that are written out here:
//   sinking   a top domino e with a copy of e below it becomes two verticals (one flip);
//   flips on the top floor, and trits with one domino on the top floor.
// First each tiling follows one sinking move, or the others if nothing sinks.  If V still has several classes, every move is used.
// So every reported class really is joined by flips and trits.  A class may in principle be split, never merged wrongly.
// No symmetry is used.  Shares no code with plug.
use std::collections::HashMap;
use std::sync::{Mutex, atomic::{AtomicUsize, Ordering::SeqCst}};
fn key(p: u64, j: u16) -> u64 { assert!(j < 256); p << 8 | j as u64 }             // a tiling type: top matching and class below
struct G { full: u32, dom: Vec<u32>, at: Vec<u32>, ms: Vec<u64>, sq: Vec<[usize; 4]>, id: Vec<usize>, nb: usize, black: u32 }
#[derive(Default)]
struct Level { kind: Vec<u8>, lab: HashMap<u32, Vec<(u64, u16)>>, rep: HashMap<u32, Vec<(u64, u16)>> }
impl G {
    fn grow(&self, k: usize, c: u32, p: u64, out: &mut Vec<(u32, u64)>) { if k == self.dom.len() { out.push((c, p)); return; }
        self.grow(k+1, c, p, out); if c & self.dom[k] == 0 { self.grow(k+1, c | self.dom[k], p | 1 << k, out); } }
    fn by(&self, c: u32) -> &[u64] { &self.ms[self.at[c as usize] as usize..self.at[c as usize+1] as usize] }                // matchings covering exactly c
    fn e(&self, x: usize, y: usize) -> usize { self.id[x*32+y] }
}
fn some_state(g: &G, below: &Level, u: u32) -> (u64, u16) {              // any tiling type over a one-class U
    let r = g.full & !u; let mut c = r;
    loop { if !g.by(c).is_empty() && below.kind[(r & !c) as usize] > 0 { return (g.by(c)[0], 0); } assert!(c > 0); c = (c-1) & r; } }
// class, among tilings over U - e, of "class j over U, plus e on the top floor"
fn lift(g: &G, below: &Level, l: &Level, u: u32, j: u16, e: usize) -> u16 {
    let v = u & !g.dom[e]; if l.kind[v as usize] == 1 { return 0; }
    let (p, c) = if l.kind[u as usize] == 1 { some_state(g, below, u) } else { l.rep[&u][j as usize] };
    let t = &l.lab[&v]; t[t.binary_search_by_key(&key(p | 1 << e, c), |z| z.0).expect("state")].1 }
fn classes(l: &Level, u: u32) -> u16 { match l.kind[u as usize] { 0 => 0, 1 => 1, _ => l.rep[&u].len() as u16 } }
fn root(f: &mut Vec<u32>, mut x: usize) -> usize { while f[x] as usize != x { let y = f[f[x] as usize]; f[x] = y; x = y as usize; } x }
fn main() {
    let z: Vec<usize> = std::env::args().skip(1).map(|x| x.parse().unwrap()).collect(); let (a, b, nmax, th) = (z[0], z[1], z[2], z[3]);
    let s = a*b; let mut dom = vec![];
    for i in 0..s { if i % b + 1 < b { dom.push(1u32 << i | 1 << (i+1)); } if i + b < s { dom.push(1u32 << i | 1 << (i+b)); } }
    let mut sq = vec![]; for i in 0..s { if i % b + 1 < b && i + b < s { sq.push([i, i+1, i+b+1, i+b]); } }
    let mut id = vec![usize::MAX; 1024];
    for (k, &d) in dom.iter().enumerate() { let (x, y) = (d.trailing_zeros() as usize, 31-d.leading_zeros() as usize); id[x*32+y] = k; id[y*32+x] = k; } let full = ((1u64 << s)-1) as u32;
    let black = (0..s).filter(|i| (i/b + i%b) % 2 == 0).fold(0, |m, i| m | 1u32 << i);
    let mut g = G { full, nb: black.count_ones() as usize, at: vec![0; full as usize+2], ms: vec![], dom, sq, id, black };
    { let mut l = vec![]; g.grow(0, 0, 0, &mut l); l.sort_unstable(); for z in &l { g.at[z.0 as usize+1] += 1; } for c in 0..=full as usize { g.at[c+1] += g.at[c]; }
      g.ms = l.into_iter().map(|z| z.1).collect(); g.ms.shrink_to_fit(); } let g = &g;
    let mut below = Level::default(); let mut l = Level::default(); l.kind = vec![0; full as usize+1]; l.kind[0] = 1;   // Q_0: only the empty tiling
    for n in 1..=nmax {
        let next = AtomicUsize::new(0); let out = Mutex::new((vec![0u8; full as usize+1], HashMap::new(), HashMap::new(), 0usize, 0usize, 0usize));
        std::thread::scope(|sc| { for _ in 0..th { sc.spawn(|| {
            let mut at = vec![u32::MAX; full as usize+1]; let mut list: Vec<(u64, u16, u32)> = vec![]; let mut f: Vec<u32> = vec![]; let (mut kinds, mut labs, mut reps, mut bal, mut states, mut quick) = (vec![], vec![], vec![], 0, 0, 0);
            loop { let lo = next.fetch_add(512, SeqCst); if lo > full as usize { break; }
              for v in lo..(lo+512).min(full as usize+1) { let v = v as u32; let r = full & !v;
                // balance: floors below the top have both classes of sites; count cells of the colour of black sites on the bottom floor
                let (vb, vw) = ((v & g.black).count_ones() as i64, (v & !g.black).count_ones() as i64); let d = 2*g.nb as i64 - s as i64;
                if vb - vw != if n % 2 == 1 { d } else { 0 } { continue; } bal += 1;
                // Quick test: Q_{n-1}(V^c) is one class, and every (P, W) has Q_{n-1}(W) one class and a top domino e with
                // Q_{n-1}(W + e) tileable.  Then e can be moved below itself and sinks, and so on until P is empty: V is one class.
                if n > 1 && l.kind[r as usize] == 1 { let (mut c, mut cnt, mut ok) = (0u32, 0, true);
                    'quick: loop { let w = r & !c; let k = l.kind[w as usize];
                        if k > 0 && !g.by(c).is_empty() { cnt += g.by(c).len();
                            if c > 0 { for &p in g.by(c) { let mut q = p; let mut good = false;
                                while k == 1 && q != 0 && !good { good = l.kind[(w | g.dom[q.trailing_zeros() as usize]) as usize] > 0; q &= q-1; }
                                if !good { ok = false; break 'quick; } } } }
                        if c == r { break; } c = (c | !r).wrapping_add(1) & r; }
                    if ok { states += cnt; quick += 1; kinds.push((v, 1)); continue; } }
                list.clear(); let mut c = 0u32;
                loop { let w = r & !c; let k = classes(&l, w);                                   // c = sites covered on the top floor, ascending
                    if k > 0 && !g.by(c).is_empty() { at[c as usize] = list.len() as u32; for &p in g.by(c) { for j in 0..k { list.push((p, j, w)); } } }
                    if c == r { break; } c = (c | !r).wrapping_add(1) & r; }
                if list.is_empty() { continue; } states += list.len();
                let find = |p: u64, j: u16, w: u32| -> usize { let c = r & !w; let k = classes(&l, w) as usize; at[c as usize] as usize + g.by(c).binary_search(&p).unwrap()*k + j as usize };
                f.clear(); f.extend(0..list.len() as u32);
                for all in [false, true] { if all && (0..list.len()).filter(|&i| f[i] as usize == i).count() == 1 { break; }
                for i in 0..list.len() { let (p, j, w) = list[i]; let mut link: Vec<usize> = vec![]; let mut q = p;
                    'sink: while q != 0 { let e = q.trailing_zeros() as usize; q &= q-1; let u = w | g.dom[e];
                        for m in 0..classes(&l, u) { if n > 1 && lift(g, &below, &l, u, m, e) == j { link.push(find(p & !(1 << e), m, u)); if !all { break 'sink; } } } }
                    if (all || link.is_empty()) && p != 0 {
                        for t in &g.sq { for o in 0..4 { let [x, y, zz, o4] = [t[o], t[(o+1)%4], t[(o+2)%4], t[(o+3)%4]];
                            let (e1, e2) = (g.e(x, y), g.e(zz, o4)); if o < 2 && p >> e1 & 1 == 1 && p >> e2 & 1 == 1 { link.push(find(p & !(1 << e1) & !(1 << e2) | 1 << g.e(y, zz) | 1 << g.e(o4, x), j, w)); }
                            // trit: vertical over x, top domino zz-h, lower domino zz-k  ->  vertical over zz, top x-h, lower x-k
                            for (h, k) in [(y, o4), (o4, y)] { let (th, tk, xh, xk) = (g.e(zz, h), g.e(zz, k), g.e(x, h), g.e(x, k));
                                if n > 1 && w >> x & 1 == 1 && p >> th & 1 == 1 && w & g.dom[tk] == 0 { let u = w | g.dom[tk];
                                    for m in 0..classes(&l, u) { if lift(g, &below, &l, u, m, tk) == j {
                                        link.push(find(p & !(1 << th) | 1 << xh, lift(g, &below, &l, u, m, xk), u & !g.dom[xk])); } } } } } } }
                    for m in link { let (x, y) = (root(&mut f, i), root(&mut f, m)); f[x.max(y)] = x.min(y) as u32; } } }
                let mut rep = vec![]; let mut lab = vec![];
                let many = (0..list.len()).filter(|&i| f[i] as usize == i).count() > 1; kinds.push((v, 1 + many as u8));
                if many { let mut name: HashMap<usize, u16> = HashMap::new(); for i in 0..list.len() { let x = root(&mut f, i); let nn = name.len() as u16;
                        let c = *name.entry(x).or_insert_with(|| { rep.push((list[i].0, list[i].1)); nn }); lab.push((key(list[i].0, list[i].1), c)); }
                    lab.sort_unstable(); lab.shrink_to_fit(); labs.push((v, lab)); reps.push((v, rep)); }
              } }
            let mut o = out.lock().unwrap(); for (v, k) in kinds { o.0[v as usize] = k; } o.1.extend(labs); o.2.extend(reps); o.3 += bal; o.4 += states; o.5 += quick;
        }); } });
        let (kind, lab, rep, bal, states, quick) = out.into_inner().unwrap(); let tile = kind.iter().filter(|&&k| k > 0).count();
        println!("{a}x{b} n={n}: balanced V {bal}, tileable {tile}, more than one class {}, states {states}, V settled by sinking alone {quick}", lab.len());
        if n > 1 && tile == bal && lab.is_empty() { println!("height {n} is good: {a}x{b}xN is connected for every N >= {n} of even volume"); return; }
        below = std::mem::replace(&mut l, Level { kind, lab, rep });
    }
}
