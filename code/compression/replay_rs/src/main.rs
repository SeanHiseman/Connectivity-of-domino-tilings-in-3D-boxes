// Second check of the descent patterns, sharing no code with replay_patterns.py.  usage: replay_rs patterns/6x6x6.txt threads
// Line: (dphi,dn,[((x,y),(x2,y2),z,z2),...]).  Claim: flips and trits inside the pattern's cells reach a tiling whose
// Phi = sum of (floor+1) over horizontal dominoes changes by dphi and whose number of horizontal dominoes changes by dn.
// Moves are taken from the unit cubes of the cell set: every 4-cycle of a face and every 6-cycle avoiding two opposite corners, found by adjacency only.
use std::collections::{HashSet, VecDeque};
fn main() {
    let g: Vec<String> = std::env::args().collect(); let th: usize = g[2].parse().unwrap(); let txt = std::fs::read_to_string(&g[1]).unwrap();
    let lines: Vec<Vec<i32>> = txt.lines().map(|l| l.split(|c: char| !(c.is_ascii_digit() || c == '-')).filter(|s| !s.is_empty()).map(|s| s.parse().unwrap()).collect()).collect();
    let next = std::sync::atomic::AtomicUsize::new(0); let res = std::sync::Mutex::new((0usize, 0usize, 0usize, vec![]));
    std::thread::scope(|sc| { for _ in 0..th { sc.spawn(|| loop {
        let i = next.fetch_add(1, std::sync::atomic::Ordering::SeqCst); if i >= lines.len() { break; }
        let r = check(&lines[i]); let mut o = res.lock().unwrap(); o.0 += 1; match r { Some(k) => o.1 = o.1.max(k), None => { o.2 += 1; o.3.push(i) } } }); } });
    let o = res.into_inner().unwrap(); println!("{} patterns checked, {} not confirmed {:?}, largest search {}", o.0, o.2, &o.3[..o.3.len().min(5)], o.1);
}
fn check(l: &[i32]) -> Option<usize> {
    let (dp, dn) = (l[0], l[1]); assert!((l.len()-2) % 6 == 0); let mut cells: Vec<[i32; 3]> = vec![]; let mut t0: Vec<u8> = vec![];
    for d in l[2..].chunks(6) { let (p, q) = ([d[0], d[1], d[4]], [d[2], d[3], d[5]]); let k = cells.len() as u8;
        assert!((0..3).map(|i| (p[i]-q[i]).abs()).sum::<i32>() == 1 && !cells.contains(&p) && !cells.contains(&q)); cells.push(p); cells.push(q); t0.push(k+1); t0.push(k); }
    let n = cells.len(); let adj = |i: usize, j: usize| (0..3).map(|k| (cells[i][k]-cells[j][k]).abs()).sum::<i32>() == 1;
    let at = |c: [i32; 3]| cells.iter().position(|&d| d == c);
    let mut cyc: Vec<Vec<usize>> = vec![]; let mut bases: Vec<[i32; 3]> = vec![];
    for c in &cells { for o in 0..8 { let b = [c[0]-(o&1), c[1]-(o>>1&1), c[2]-(o>>2&1)]; if !bases.contains(&b) { bases.push(b); } } }
    let mut faces: HashSet<Vec<usize>> = HashSet::new();
    for b in &bases { let q: Vec<Option<usize>> = (0..8).map(|o| at([b[0]+(o&1), b[1]+(o>>1&1), b[2]+(o>>2&1)])).collect();
        for (u, v) in [(1, 2), (1, 4), (2, 4)] { let w = 7-u-v; for s in [0, w] { if let (Some(a), Some(c), Some(d), Some(e)) = (q[s], q[s|u], q[s|u|v], q[s|v]) { faces.insert(vec![a, c, d, e]); } } }
        for s in 0..4usize { let mut c = vec![]; let mut cur = s ^ 1; let mut last = 0; for i in 0..6 { c.push(q[cur]); let m = [[2usize, 1, 4], [4, 1, 2]][0][i%3]; last = cur; cur ^= m; } // around the hexagon between s and its opposite corner
            let _ = last; let mut z = s ^ 1; let mut ok = z == cur; for i in 0..6 { if z == s || z == 7-s { ok = false } z ^= [2usize, 1, 4][i%3]; } if ok && c.iter().all(|x| x.is_some()) { cyc.push(c.into_iter().map(|x| x.unwrap()).collect()); } } }
    for f in faces { cyc.push(f); } for c in &cyc { for i in 0..c.len() { assert!(adj(c[i], c[(i+1)%c.len()])); } }
    let val = |t: &[u8]| { let (mut s, mut h) = (0, 0); for i in 0..n { if cells[i][2] == cells[t[i] as usize][2] { s += cells[i][2]+1; h += 1; } } (s/2, h/2) };
    let v0 = val(&t0); let mut seen: HashSet<Vec<u8>> = HashSet::new(); seen.insert(t0.clone()); let mut q = VecDeque::from([t0]);
    while let Some(t) = q.pop_front() { let v = val(&t); if (v.0-v0.0, v.1-v0.1) == (dp, dn) { return Some(seen.len()); } if seen.len() > 3_000_000 { return None; }
        for c in &cyc { let m = c.len(); for s in 0..2 { if (0..m/2).all(|i| t[c[(2*i+s)%m]] as usize == c[(2*i+s+1)%m]) { let mut u = t.clone();
            for i in 0..m/2 { let (x, y) = (c[(2*i+s+1)%m], c[(2*i+s+2)%m]); u[x] = y as u8; u[y] = x as u8; } if seen.insert(u.clone()) { q.push_back(u); } } } } }
    None
}
