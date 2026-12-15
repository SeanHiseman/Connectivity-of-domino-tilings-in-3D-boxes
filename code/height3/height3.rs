// Height-3 boxes D x {0,1,2}, D = L x M sites.
// Projected height H = h0 - h1 + h2 on the (L+1)x(M+1) corners of D.
// For every tiling and every strict local extremum p of H at an interior corner,
// test whether H can be pushed toward the interior at p (max: H(p)-4, min: H(p)+4)
//   (a) by one move, or
//   (b) after a sequence of H-preserving moves (BFS over the H-fibre component).
// Reports counts and examples of failures.
use std::collections::{HashSet, VecDeque};
use std::env;

struct G {
    l: usize,
    m: usize,
    n: usize,
    k: usize,
    step: [usize; 3],
}

impl G {
    fn xyz(&self, i: usize) -> (usize, usize, usize) {
        (i % self.l, (i / self.l) % self.m, i / (self.l * self.m))
    }
    fn up(&self, i: usize, d: usize) -> Option<usize> {
        let (x, y, z) = self.xyz(i);
        let ok = match d {
            0 => x + 1 < self.l,
            1 => y + 1 < self.m,
            _ => z + 1 < 3,
        };
        if ok { Some(i + self.step[d]) } else { None }
    }
    fn nb(&self, i: usize) -> Vec<usize> {
        let (x, y, z) = self.xyz(i);
        let mut v = vec![];
        for d in 0..3 {
            if let Some(j) = self.up(i, d) {
                v.push(j)
            }
        }
        if x > 0 { v.push(i - 1) }
        if y > 0 { v.push(i - self.l) }
        if z > 0 { v.push(i - self.l * self.m) }
        v
    }
}

fn enumerate(g: &G) -> Vec<u64> {
    let mut out = vec![];
    let mut cov = vec![false; g.n];
    fn rec(g: &G, cov: &mut Vec<bool>, pos: usize, key: u64, out: &mut Vec<u64>) {
        let mut i = pos;
        while i < g.n && cov[i] {
            i += 1
        }
        if i == g.n {
            out.push(key);
            return;
        }
        for d in 0..3 {
            if let Some(j) = g.up(i, d) {
                if !cov[j] {
                    cov[i] = true;
                    cov[j] = true;
                    rec(g, cov, i + 1, key * 3 + d as u64, out);
                    cov[i] = false;
                    cov[j] = false;
                }
            }
        }
    }
    rec(g, &mut cov, 0, 0, &mut out);
    out
}

fn decode(g: &G, key: u64, p: &mut Vec<usize>) {
    let mut digits = vec![0u8; g.k];
    let mut x = key;
    for t in 0..g.k {
        digits[t] = (x % 3) as u8;
        x /= 3;
    }
    for i in 0..g.n {
        p[i] = usize::MAX
    }
    let mut t = g.k;
    for i in 0..g.n {
        if p[i] != usize::MAX {
            continue;
        }
        t -= 1;
        let j = i + g.step[digits[t] as usize];
        p[i] = j;
        p[j] = i;
    }
}

fn encode(g: &G, p: &[usize]) -> u64 {
    let mut key = 0u64;
    for i in 0..g.n {
        if p[i] > i {
            let d = p[i] - i;
            let digit = if d == g.step[0] { 0 } else if d == g.step[1] { 1 } else { 2 };
            key = key * 3 + digit;
        }
    }
    key
}

fn cycles(g: &G) -> Vec<Vec<usize>> {
    let nb: Vec<Vec<usize>> = (0..g.n).map(|i| g.nb(i)).collect();
    let mut out = vec![];
    for s in 0..g.n {
        let mut path = vec![s];
        fn rec(nb: &Vec<Vec<usize>>, s: usize, path: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
            let last = *path.last().unwrap();
            for &w in &nb[last] {
                if w == s && (path.len() == 4 || path.len() == 6) && path[1] < path[path.len() - 1] {
                    out.push(path.clone());
                }
                if w > s && path.len() < 6 && !path.contains(&w) {
                    path.push(w);
                    rec(nb, s, path, out);
                    path.pop();
                }
            }
        }
        rec(&nb, s, &mut path, &mut out);
    }
    out
}

fn moves(cyc: &[Vec<usize>], p: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
    out.clear();
    for c in cyc {
        let k = c.len();
        for sh in 0..2 {
            let mut ok = true;
            for i in 0..k / 2 {
                if p[c[(sh + 2 * i) % k]] != c[(sh + 2 * i + 1) % k] {
                    ok = false;
                    break;
                }
            }
            if !ok {
                continue;
            }
            let mut q = p.clone();
            for i in 0..k / 2 {
                let a = c[(sh + 2 * i + 1) % k];
                let b = c[(sh + 2 * i + 2) % k];
                q[a] = b;
                q[b] = a;
            }
            out.push(q);
        }
    }
}

// H on corners (i,j), 0<=i<=L, 0<=j<=M, index i + (L+1) j.
fn height(g: &G, p: &[usize]) -> Vec<i32> {
    let (l, m) = (g.l, g.m);
    // mv[site][dir] for dir 0:+x 1:+y : m value of edge to the + neighbour
    let mut mv = vec![[0i32; 2]; l * m];
    for i in 0..g.n {
        let j = p[i];
        if j > i {
            let (x, y, z) = g.xyz(i);
            let (_, _, z2) = g.xyz(j);
            if z == z2 {
                let s = x + l * y;
                let dir = if j - i == 1 { 0 } else { 1 };
                mv[s][dir] += if z == 1 { -1 } else { 1 };
            }
        }
    }
    let w = l + 1;
    let mut h = vec![0i32; w * (m + 1)];
    for i in 0..=l {
        if i > 0 {
            let blk = (i - 1) % 2 == 0; // site (i-1,0)
            h[i] = h[i - 1] + if blk { 1 } else { -1 };
        }
        for j in 1..=m {
            // north from (i,j-1): separates site (i-1,j-1) west and (i,j-1) east
            let mm = if i >= 1 && i < l { mv[(i - 1) + l * (j - 1)][0] } else { 0 };
            let blk = (i + j) % 2 == 0; // (i-1)+(j-1) even
            let d = 1 - 4 * mm;
            h[i + w * j] = h[i + w * (j - 1)] + if blk { d } else { -d };
        }
    }
    h
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let l: usize = args[1].parse().unwrap();
    let m: usize = args[2].parse().unwrap();
    if args.len() > 3 && args[3] == "fibre" { fibre_mode(l, m); return; }
    let cap: usize = if args.len() > 3 { args[3].parse().unwrap() } else { 200000 };
    let n = l * m * 3;
    let g = G { l, m, n, k: n / 2, step: [1, l, l * m] };
    let keys = enumerate(&g);
    eprintln!("tilings {}", keys.len());
    let cyc = cycles(&g);
    let w = l + 1;
    let interior: Vec<usize> = (1..m).flat_map(|j| (1..l).map(move |i| i + w * j)).collect();
    let corner_nb = |c: usize| -> [usize; 4] { [c - 1, c + 1, c - w, c + w] };
    // planar target: floor 0 straight along an even side, floors 1,2 vertical
    let mut p0 = vec![usize::MAX; n];
    for i in 0..(l * m) {
        let (x, y, _) = g.xyz(i);
        let j = if l % 2 == 0 { if x % 2 == 0 { i + 1 } else { i - 1 } } else { if y % 2 == 0 { i + l } else { i - l } };
        p0[i] = j;
        p0[i + l * m] = i + 2 * l * m;
        p0[i + 2 * l * m] = i + l * m;
    }
    let h0 = height(&g, &p0);
    let mut desig_stats = [0u64; 4]; // none, direct, after, fail(any)
    let mut p = vec![0usize; n];
    let mut mvbuf = vec![];
    let mut mvbuf2 = vec![];
    let (mut ext_total, mut direct, mut after, mut fail, mut cutfail) = (0u64, 0u64, 0u64, 0u64, 0u64);
    let mut fail_examples: Vec<(u64, usize, i32)> = vec![];
    let mut max_fibre = 0usize;
    for (ti, &key) in keys.iter().enumerate() {
        decode(&g, key, &mut p);
        let h = height(&g, &p);
        // designated corner: maximize |h-h0| ; among positive maxima take max h, among negative minima take min h
        let mut desig: Option<usize> = None;
        {
            let dmax = interior.iter().map(|&c| h[c] - h0[c]).max().unwrap_or(0);
            let dmin = interior.iter().map(|&c| h[c] - h0[c]).min().unwrap_or(0);
            if dmax > 0 {
                desig = interior.iter().cloned().filter(|&c| h[c] - h0[c] == dmax).max_by_key(|&c| h[c]);
            } else if dmin < 0 {
                desig = interior.iter().cloned().filter(|&c| h[c] - h0[c] == dmin).min_by_key(|&c| h[c]);
            }
        }
        if desig.is_none() { desig_stats[0] += 1; }
        for &c in &interior {
            let hv = h[c];
            let nbv = corner_nb(c);
            let sign: i32 = if nbv.iter().all(|&q| h[q] < hv) {
                -1
            } else if nbv.iter().all(|&q| h[q] > hv) {
                1
            } else {
                continue;
            };
            ext_total += 1;
            // target: same H except at c, shifted by 4*sign
            let is_target = |h2: &Vec<i32>| -> bool {
                h2.iter().enumerate().all(|(idx, &v)| if idx == c { v == hv + 4 * sign } else { v == h[idx] })
            };
            moves(&cyc, &mut p, &mut mvbuf);
            if mvbuf.iter().any(|q| is_target(&height(&g, q))) {
                direct += 1;
                if desig == Some(c) { desig_stats[1] += 1; }
                continue;
            }
            // BFS over H-preserving moves
            let mut seen: HashSet<u64> = HashSet::new();
            let mut dq: VecDeque<Vec<usize>> = VecDeque::new();
            seen.insert(key);
            dq.push_back(p.clone());
            let mut found = false;
            let mut cutseen = has_cut(&g, &p);
            while let Some(mut q) = dq.pop_front() {
                moves(&cyc, &mut q, &mut mvbuf2);
                for r in mvbuf2.iter() {
                    let h2 = height(&g, r);
                    if is_target(&h2) {
                        found = true;
                        break;
                    }
                    if h2 == h {
                        let kk = encode(&g, r);
                        if seen.insert(kk) {
                            if has_cut(&g, r) { cutseen = true; }
                            dq.push_back(r.clone());
                        }
                    }
                }
                if found || seen.len() > cap {
                    break;
                }
            }
            max_fibre = max_fibre.max(seen.len());
            if desig == Some(c) { if found { desig_stats[2] += 1; } else { desig_stats[3] += 1; } }
            if found {
                after += 1;
            } else if cutseen {
                cutfail += 1;
            } else {
                fail += 1;
                if fail_examples.len() < 40 {
                    fail_examples.push((key, c, sign));
                }
            }
        }
        if ti % 1000000 == 0 && ti > 0 {
            eprintln!("{} done; ext {} direct {} after {} fail {}", ti, ext_total, direct, after, fail);
        }
    }
    println!(
        "L={} M={} tilings={} extrema={} direct={} after_fibre_moves={} fail_but_fibre_has_cut={} fail_no_cut={} max_fibre_explored={}",
        l, m, keys.len(), ext_total, direct, after, cutfail, fail, max_fibre
    );
    println!("designated corner (target = straight planar): none={} direct={} after={} fail={}", desig_stats[0], desig_stats[1], desig_stats[2], desig_stats[3]);
    for (key, c, sign) in fail_examples {
        decode(&g, key, &mut p);
        let h = height(&g, &p);
        println!("FAIL key={} corner=({},{}) sign={}", key, c % w, c / w, sign);
        print_tiling(&g, &p);
        println!("H rows (j from M down to 0):");
        for j in (0..=m).rev() {
            let row: Vec<String> = (0..=l).map(|i| format!("{:4}", h[i + w * j])).collect();
            println!("{}", row.join(""));
        }
    }
}

fn has_cut(g: &G, p: &[usize]) -> bool {
    // x-cuts
    for c in 1..g.l {
        let mut ok = true;
        for i in 0..g.n { let (x,_,_) = g.xyz(i); if x == c - 1 && p[i] == i + 1 { ok = false; break; } }
        if ok { return true; }
    }
    for c in 1..g.m {
        let mut ok = true;
        for i in 0..g.n { let (_,y,_) = g.xyz(i); if y == c - 1 && p[i] == i + g.l { ok = false; break; } }
        if ok { return true; }
    }
    for c in 1..3 {
        let mut ok = true;
        for i in 0..g.n { let (_,_,z) = g.xyz(i); if z == c - 1 && p[i] == i + g.l * g.m { ok = false; break; } }
        if ok { return true; }
    }
    false
}

fn print_tiling(g: &G, p: &[usize]) {
    // per floor, per site: direction symbol
    for z in 0..3 {
        println!("floor {}", z);
        for y in (0..g.m).rev() {
            let mut s = String::new();
            for x in 0..g.l {
                let i = x + g.l * (y + g.m * z);
                let j = p[i];
                let (a, b, c) = g.xyz(j);
                let ch = if c > z { '^' } else if c < z { 'v' } else if a > x { '>' } else if a < x { '<' } else if b > y { 'n' } else { 's' };
                s.push(ch);
            }
            println!("  {}", s);
        }
    }
}


// Fibre mode: partition tilings into H-fibres (classes under H-preserving moves).
// For each fibre collect the set of single-corner pushes (corner, sign) available from some member,
// whether some member has a cut, and test descent toward several planar targets.
fn fibre_mode(l: usize, m: usize) {
    let n = l * m * 3;
    let g = G { l, m, n, k: n / 2, step: [1, l, l * m] };
    let keys = enumerate(&g);
    eprintln!("tilings {}", keys.len());
    let cyc = cycles(&g);
    let w = l + 1;
    let interior: Vec<usize> = (1..m).flat_map(|j| (1..l).map(move |i| i + w * j)).collect();
    // planar targets: H of planar tilings on floor 0 with floors 1,2 vertical.
    // collect all planar height functions by enumerating planar tilings of D
    let gp = G { l, m, n: l * m, k: l * m / 2, step: [1, l, l * m] };
    let mut planar: Vec<Vec<i32>> = vec![];
    {
        // enumerate planar matchings
        let mut pp = vec![usize::MAX; l * m];
        fn rec(gp: &G, pp: &mut Vec<usize>, pos: usize, out: &mut Vec<Vec<usize>>) {
            let mut i = pos;
            while i < gp.n && pp[i] != usize::MAX { i += 1 }
            if i == gp.n { out.push(pp.clone()); return; }
            let (x, y, _) = (i % gp.l, i / gp.l, 0);
            if x + 1 < gp.l && pp[i + 1] == usize::MAX { pp[i] = i + 1; pp[i + 1] = i; rec(gp, pp, i + 1, out); pp[i] = usize::MAX; pp[i + 1] = usize::MAX; }
            if y + 1 < gp.m { pp[i] = i + gp.l; pp[i + gp.l] = i; rec(gp, pp, i + 1, out); pp[i] = usize::MAX; pp[i + gp.l] = usize::MAX; }
        }
        let mut mats = vec![];
        rec(&gp, &mut pp, 0, &mut mats);
        for mt in mats {
            let mut p3 = vec![0usize; n];
            for i in 0..(l * m) {
                p3[i] = mt[i];
                p3[i + l * m] = i + 2 * l * m;
                p3[i + 2 * l * m] = i + l * m;
            }
            planar.push(height(&g, &p3));
        }
    }
    eprintln!("planar tilings {}", planar.len());
    let nt = keys.len();
    let mut visited = vec![false; nt];
    let mut p = vec![0usize; n];
    let mut mv = vec![];
    let (mut nfib, mut fib_cut, mut fib_planar) = (0u64, 0u64, 0u64);
    // per planar target: number of non-cut, non-target fibres with no push toward target
    let mut stuck = vec![0u64; planar.len()];
    let mut stuck_any_target_all = 0u64; // fibres (no cut, H not planar) stuck for EVERY planar target
    let mut stuck_some = 0u64; // fibres (no cut, H not planar) with no push toward their nearest planar target
    let mut examples: Vec<u64> = vec![];
    let mut maxfib = 0usize;
    for start in 0..nt {
        if visited[start] { continue; }
        nfib += 1;
        visited[start] = true;
        decode(&g, keys[start], &mut p);
        let h = height(&g, &p);
        let mut stack = vec![start];
        let mut members = 0usize;
        let mut cut = false;
        let mut pushes: HashSet<(usize, i32)> = HashSet::new();
        while let Some(t) = stack.pop() {
            members += 1;
            decode(&g, keys[t], &mut p);
            if has_cut(&g, &p) { cut = true; }
            moves(&cyc, &mut p, &mut mv);
            for q in mv.iter() {
                let h2 = height(&g, q);
                let mut diff = vec![];
                for &c in &interior { if h2[c] != h[c] { diff.push((c, h2[c] - h[c])); } }
                if diff.is_empty() {
                    let kk = encode(&g, q);
                    let idx = keys.binary_search(&kk).unwrap();
                    if !visited[idx] { visited[idx] = true; stack.push(idx); }
                } else if diff.len() == 1 {
                    pushes.insert((diff[0].0, diff[0].1.signum()));
                }
            }
        }
        maxfib = maxfib.max(members);
        if cut { fib_cut += 1; continue; }
        let is_planar = planar.iter().any(|h0| interior.iter().all(|&c| h0[c] == h[c]));
        if is_planar { fib_planar += 1; continue; }
        let mut all_stuck = true;
        let mut best_d = i32::MAX;
        let mut best_ok = false;
        for (ti, h0) in planar.iter().enumerate() {
            let ok = interior.iter().any(|&c| h[c] != h0[c] && pushes.contains(&(c, (h0[c] - h[c]).signum())));
            if !ok { stuck[ti] += 1; } else { all_stuck = false; }
            let d: i32 = interior.iter().map(|&c| (h[c] - h0[c]).abs()).sum();
            if d < best_d { best_d = d; best_ok = ok; } else if d == best_d { best_ok = best_ok || ok; }
        }
        if all_stuck { stuck_any_target_all += 1; if examples.len() < 20 { examples.push(keys[start]); } }
        if !best_ok { stuck_some += 1; }
    }
    let worst = stuck.iter().max().unwrap();
    let best = stuck.iter().min().unwrap();
    println!("L={} M={} tilings={} fibres={} max_fibre={} fibres_with_cut={} planar_fibres={} other={}", l, m, nt, nfib, maxfib, fib_cut, fib_planar, nfib - fib_cut - fib_planar);
    println!("stuck for every planar target: {}  stuck toward some nearest target: {}", stuck_any_target_all, stuck_some);
    println!("per-target stuck counts: min {} max {} (targets {})", best, worst, planar.len());
    for (ti, c) in stuck.iter().enumerate() { if *c == *best { println!("best target index {} stuck {}", ti, c); break; } }
    for key in examples {
        decode(&g, key, &mut p);
        let h = height(&g, &p);
        println!("STUCK key={}", key);
        print_tiling(&g, &p);
        for j in (0..=m).rev() {
            let row: Vec<String> = (0..=l).map(|i| format!("{:4}", h[i + w * j])).collect();
            println!("{}", row.join(""));
        }
    }
}
