// Independent check. Generate polyominoes first, then their planar matchings.
// Planar sites are x + 64*y. Shape offsets after normalization fit in a row.
use std::collections::HashSet;
type Site = i16;
const STEPS: [Site; 4] = [1, 64, -1, -64];
fn gap(x: Site, y: Site) -> Site {
    let d = (x - y).abs();
    d / 64 + (d % 64).min(65 - d % 64)
}
fn normalize(mut v: Vec<Site>) -> Vec<Site> {
    v.sort_unstable();
    let x = v[0];
    for z in &mut v {
        *z -= x;
    }
    v
}
fn sep(a: &[Site], b: &[Site], u: Site) -> Site {
    a.iter()
        .flat_map(|&x| b.iter().map(move |y| gap(x, y + u)))
        .min()
        .unwrap()
}
fn xy(n: Site) -> (Site, Site) {
    let y = (n + 32).div_euclid(64);
    (n - 64 * y, y)
}
// Attach an isolated edge inside the other sites' bounding rectangle.
// Both witness sites must lie in the diagonal strip of the moving edge.
fn add_single(a: &[Site], b: &[Site], out: &mut HashSet<Vec<Site>>) {
    let far = !b.is_empty() && sep(a, b, 0) > 3;
    let mut q = a.to_vec();
    q.extend(b);
    let bounds: Vec<_> = q.iter().map(|&z| xy(z)).collect();
    for x in bounds.iter().map(|v| v.0).min().unwrap()..=bounds.iter().map(|v| v.0).max().unwrap() {
        for y in
            bounds.iter().map(|v| v.1).min().unwrap()..=bounds.iter().map(|v| v.1).max().unwrap()
        {
            for t in [1, 64] {
                let u = x + 64 * y;
                let h = [u, u + t];
                if sep(&q, &h, 0) < 2 || far && (sep(a, &h, 0) > 3 || sep(b, &h, 0) > 3) {
                    continue;
                }
                if ![-1, 1].iter().any(|&i| {
                    [-1, 1].iter().all(|&j| {
                        bounds.iter().any(|&(r, s)| {
                            let dx = 2 * (r - x) - (t == 1) as i16;
                            let dy = 2 * (s - y) - (t == 64) as i16;
                            j * (dx + i * dy) >= 5 && (dx - i * dy).abs() <= 3
                        })
                    })
                }) {
                    continue;
                }
                let mut p = q.clone();
                p.extend(h);
                out.insert(normalize(p));
            }
        }
    }
}
fn animals(n: usize) -> HashSet<Vec<Site>> {
    let mut p: Vec<HashSet<Vec<Site>>> = vec![HashSet::from([vec![0]])];
    for n in 1..n {
        let mut q = HashSet::new();
        for v in &p[n - 1] {
            for &x in v {
                for d in STEPS {
                    if !v.contains(&(x + d)) {
                        let mut w = v.clone();
                        w.push(x + d);
                        q.insert(normalize(w));
                    }
                }
            }
        }
        p.push(q)
    }
    let mut result = p.pop().unwrap();
    // The dispersion test joins 2+4. Four edges need 2+6 and 4+4. For five edges
    // use 4+6, 8+2 and 4+4+2, with the singleton handled separately.
    let parts: &[(usize, usize, Site)] = match n {
        6 => &[(2, 4, 3)],
        8 => &[(2, 6, 4), (4, 4, 5)],
        10 => &[(4, 6, 3), (4, 4, 7)],
        _ => return result,
    };
    if n == 8 {
        // A pair and two singleton edges, one within three of the pair,
        // the second within four of the first six sites.
        for a in &p[3] {
            for x in -7..=7 {
                for y in -7..=7 {
                    for d in [1, 64] {
                        let u = x + 64 * y;
                        if !(2..=3).contains(&sep(a, &[0, d], u)) {
                            continue;
                        }
                        let mut b = a.clone();
                        b.extend([u, u + d]);
                        for i in -12..=12 {
                            for j in -12..=12 {
                                for t in [1, 64] {
                                    let v = i + 64 * j;
                                    if (2..=4).contains(&sep(&b, &[0, t], v)) {
                                        let mut c = b.clone();
                                        c.extend([v, v + t]);
                                        result.insert(normalize(c));
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    if n == 10 {
        for a in &p[7] {
            add_single(a, &[], &mut result)
        }
    }
    for &(i, j, limit) in parts {
        let reach = i as Site + j as Site - 2 + limit;
        for a in &p[i - 1] {
            for b in &p[j - 1] {
                for dx in -reach..=reach {
                    for dy in -reach..=reach {
                        let v = dx + 64 * dy;
                        if !(2..=limit).contains(&sep(a, b, v)) {
                            continue;
                        }
                        let other: Vec<_> = b.iter().map(|y| y + v).collect();
                        if i + j == n {
                            let mut w = a.clone();
                            w.extend(other);
                            result.insert(normalize(w));
                        } else {
                            add_single(a, &other, &mut result);
                        }
                    }
                }
            }
        }
    }
    result
}

// Return the least translated site set under the eight planar symmetries.
fn canonical(a: &[Site]) -> Vec<Site> {
    let mut best = a.to_vec();
    for i in [-1, 1] {
        for j in [-1, 1] {
            for swap in [true, false] {
                let b = normalize(
                    a.iter()
                        .map(|&n| {
                            let y = (n + 32) / 64;
                            let x = n - 64 * y;
                            if swap {
                                i * y + 64 * j * x
                            } else {
                                i * x + 64 * j * y
                            }
                        })
                        .collect(),
                );
                best = best.min(b);
            }
        }
    }
    best
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct Edge(Site, Site);
fn tile(a: Site, b: Site) -> Edge {
    Edge(a.min(b), a.max(b))
}
impl Edge {
    fn has(self, x: Site) -> bool {
        self.0 == x || self.1 == x
    }
    fn shift(self, t: Site) -> Edge {
        Edge(self.0 + t, self.1 + t)
    }
}
type Board = [Vec<Edge>; 3];
fn occupied(l: &[Edge], x: Site) -> bool {
    l.iter().any(|e| e.has(x))
}

// A square reduction is monotone in the two partially assigned outer matchings.
fn ok([m, b, t]: &Board) -> bool {
    for &e in m {
        if b.contains(&e) || t.contains(&e) {
            return false;
        }
        for j in [-1, 1] {
            let d = if e.1 - e.0 == 1 { 64 * j } else { j };
            let a = tile(e.0, e.0 + d);
            let f = tile(e.1, e.1 + d);
            let left = b.contains(&a) as u8 + 2 * t.contains(&a) as u8;
            let right = b.contains(&f) as u8 + 2 * t.contains(&f) as u8;
            if left & right != 0 || (left | right != 0 && m.contains(&e.shift(d))) {
                return false;
            }
            if left != 0 && right != 0 && !(occupied(m, e.0 + d) && occupied(m, e.1 + d)) {
                return false;
            }
        }
    }
    true
}
fn trim(p: &mut Board) {
    let [m, b, t] = p;
    for l in [b, t] {
        l.retain(|e| occupied(m, e.0) || occupied(m, e.1));
    }
}
// Cache only the four-edge calculation, which has no external sites.
thread_local! {
 static CACHE:std::cell::RefCell<std::collections::HashMap<Board,(u8,u8)>>=Default::default();
}
fn possible(p: &Board, r: u8, sets: &HashSet<Vec<Site>>, remote: &[Site]) -> bool {
    if p[0].len() != 4 || r < 2 {
        return round(p, r, sets, remote);
    }
    if let Some((lo, hi)) = CACHE.with(|c| c.borrow().get(p).copied()) {
        if r <= lo {
            return true;
        }
        if r >= hi {
            return false;
        }
    }
    let answer = round(p, r, sets, remote);
    CACHE.with(|c| {
        let mut c = c.borrow_mut();
        if c.len() >= 200000 {
            c.clear()
        }
        let entry = c.entry(p.clone()).or_insert((0, u8::MAX));
        if answer {
            entry.0 = r
        } else {
            entry.1 = r
        }
    });
    answer
}
fn round(p: &Board, r: u8, sets: &HashSet<Vec<Site>>, remote: &[Site]) -> bool {
    // Stop before using any move that might be blocked by a remote middle site.
    if !remote.is_empty()
        && p[0]
            .iter()
            .any(|e| remote.iter().any(|&z| gap(z, e.0) <= 1 || gap(z, e.1) <= 1))
    {
        return true;
    }
    if !ok(p) {
        return false;
    }
    let sites = normalize(p[0].iter().flat_map(|e| [e.0, e.1]).collect());
    if !sets.contains(&sites) {
        if p[0].len() == 3 {
            // If a pair remains, the final pair test needs a gap of four.
            let original: Vec<_> = p[0].iter().flat_map(|e| [e.0, e.1]).collect();
            return components(&original)
                .iter()
                .any(|g| g.len() == 4 && sep(g, remote, 0) < 4);
        }
        return false;
    }
    r == 0 || each_move(p, |q| possible(q, r - 1, sets, remote))
}
fn each_move(p: &Board, mut next: impl FnMut(&Board) -> bool) -> bool {
    for k in [1, 2] {
        for (i, &a) in p[0].iter().enumerate() {
            for (j, &b) in p[k].iter().enumerate() {
                // A perpendicular pair with one common projected site gives three corners.
                if a.1 - a.0 == b.1 - b.0 {
                    continue;
                }
                let u = if b.has(a.0) {
                    a.0
                } else if b.has(a.1) {
                    a.1
                } else {
                    continue;
                };
                let v = a.0 + a.1 - u;
                let x = b.0 + b.1 - u;
                let y = x + v - u;
                if occupied(&p[k], y) {
                    continue;
                }
                let mut q = p.clone();
                q[0][i] = tile(v, y);
                q[k][j] = tile(x, y);
                trim(&mut q);
                if occupied(&p[3 - k], y) {
                    if !next(&q) {
                        return false;
                    }
                } else if !STEPS.iter().any(|&d| {
                    if occupied(&p[1], y + d) || occupied(&p[2], y + d) {
                        return false;
                    }
                    q[3 - k].push(tile(y, y + d));
                    let good = next(&q);
                    q[3 - k].pop();
                    good
                }) {
                    return false;
                }
            }
        }
    }
    for k in 0..3 {
        for (i, &a) in p[k].iter().enumerate() {
            for (j, &b) in p[k][..i].iter().enumerate() {
                if a.1 - a.0 == b.1 - b.0 && gap(a.0, b.0) == 1 {
                    let mut q = p.clone();
                    q[k][i] = tile(a.0, b.0);
                    q[k][j] = tile(a.1, b.1);
                    trim(&mut q);
                    if !next(&q) {
                        return false;
                    }
                }
            }
        }
    }
    true
}
// Use a fixed vertical cut. Enumerate the initial sites in every orientation.
// Follow a singleton's actual zigzag to check for a blocking site.
fn cut_survives(p: &Board, limit: i16, r: u8) -> bool {
    let x = |z| xy(z).0;
    let sites: Vec<_> = p[0].iter().flat_map(|e| [e.0, e.1]).collect();
    if sites.iter().any(|&z| x(z) >= limit - 1) {
        return true;
    }
    if !ok(p) {
        return false;
    }
    let parts = components(&sites);
    if parts.iter().all(|g| g.len() == 2) {
        return false;
    }
    for g in parts.iter().filter(|g| g.len() == 2) {
        let mut blocked = false;
        for (&u, &v) in [(&g[0], &g[1]), (&g[1], &g[0])] {
            for h in STEPS {
                if (v - u).abs() == h.abs() || x(v + h) >= x(u) {
                    continue;
                }
                if !p[1..].iter().any(|l| l.contains(&tile(u, u + h))) {
                    continue;
                }
                let mut site = v;
                let (mut step, mut other) = (h, v - u);
                while sites.iter().any(|&z| x(z) <= x(site)) {
                    site += step;
                    if sites.contains(&(site + step)) || sites.contains(&(site + other)) {
                        blocked = true;
                        break;
                    }
                    std::mem::swap(&mut step, &mut other);
                }
            }
        }
        if !blocked {
            return false;
        }
    }
    r == 0 || each_move(p, |q| cut_survives(q, limit, r - 1))
}
fn check_cuts(size: usize, sets: &HashSet<Vec<Site>>) {
    for a in sets {
        let max = a.iter().map(|&z| xy(z).0).max().unwrap();
        let limit = max
            + if a.iter().all(|&z| xy(z).0 == max) {
                3
            } else {
                2
            };
        covers(a, &mut [vec![], vec![], vec![]], 0, &mut |p| {
            assert!(!cut_survives(p, limit, 7), "{:?}", p)
        });
    }
    println!("{} edges, one-sided bound verified", size / 2);
}
// Add a whole floor at a time, then pass the completed record to the caller.
fn covers(sites: &[Site], p: &mut Board, k: usize, cb: &mut dyn FnMut(&Board)) {
    if k == 3 {
        cb(p);
        return;
    }
    if let Some(&x) = sites.iter().find(|&&x| !occupied(&p[k], x)) {
        for d in STEPS {
            let y = x + d;
            if occupied(&p[k], y)
                || (!sites.contains(&y) && (k == 0 || (k == 2 && occupied(&p[1], y))))
            {
                continue;
            }
            p[k].push(tile(x, y));
            if k == 0 || ok(p) {
                covers(sites, p, k, cb)
            }
            p[k].pop();
        }
    } else {
        covers(sites, p, k + 1, cb)
    }
}
fn components(a: &[Site]) -> Vec<Vec<Site>> {
    let mut left = a.to_vec();
    let mut all = vec![];
    while let Some(u) = left.pop() {
        let mut q = vec![u];
        while let Some(i) = left.iter().position(|&z| q.iter().any(|&w| gap(z, w) == 1)) {
            q.push(left.swap_remove(i))
        }
        all.push(q)
    }
    all.sort_by_key(|x| x.len());
    all
}
fn verify(a: &[Site], sets: &HashSet<Vec<Site>>, small: &HashSet<Vec<Site>>, count: &mut usize) {
    let blank = || [vec![], vec![], vec![]];
    if a.len() >= 8 {
        // Join the records of the individual clusters, testing pairs first.
        let mut allowed = vec![];
        let groups = components(a);
        let check_pair = a.len() == 10 || groups.len() == 3;
        for g in groups {
            let mut records = vec![];
            let remote: Vec<_> = a.iter().copied().filter(|z| !g.contains(z)).collect();
            covers(&g, &mut blank(), 0, &mut |p| {
                if !check_pair || g.len() != 4 || possible(p, 4, small, &remote) {
                    records.push(p.clone())
                }
            });
            if records.is_empty() {
                return;
            }
            allowed.push(records);
        }
        fn join(v: &[Vec<Board>], s: &mut Board, sets: &HashSet<Vec<Site>>, count: &mut usize) {
            if v.is_empty() {
                *count += 1;
                assert!(
                    !possible(s, if s[0].len() == 4 { 10 } else { 6 }, sets, &[]),
                    "{:?}",
                    s
                );
                return;
            }
            for t in &v[0] {
                if t[1..].iter().flatten().any(|e| {
                    [e.0, e.1]
                        .iter()
                        .any(|&x| occupied(&s[1], x) || occupied(&s[2], x))
                }) {
                    continue;
                }
                for k in 0..3 {
                    s[k].extend(&t[k])
                }
                join(&v[1..], s, sets, count);
                for k in 0..3 {
                    let n = s[k].len() - t[k].len();
                    s[k].truncate(n)
                }
            }
        }
        join(&allowed, &mut blank(), sets, count);
    } else {
        covers(a, &mut blank(), 0, &mut |p| {
            *count += 1;
            let radius = if a.len() == 4 { 4i16 } else { 5 };
            let mut wall = vec![];
            for x in -12..=12 {
                for y in -12..=12 {
                    let z = x + y * 64;
                    if a.iter().map(|&v| gap(z, v)).min() == Some(radius) {
                        wall.push(z)
                    }
                }
            }
            let rounds = if a.len() == 4 { 4 } else { 8 };
            assert!(!possible(p, rounds, sets, &wall), "{:?}", p);
        })
    }
}
fn main() {
    let small = animals(4);
    for size in [4, 6, 8, 10] {
        let sets = animals(size);
        if size <= 6 {
            check_cuts(size, &sets);
        }

        let list: Vec<_> = sets.iter().filter(|a| canonical(a) == **a).collect();
        let workers = if size >= 8 { 4 } else { 1 };
        let count: usize = std::thread::scope(|scope| {
            let mut jobs = vec![];
            for chunk in list.chunks(list.len().div_ceil(workers)) {
                let (sets, small) = (&sets, &small);
                jobs.push(scope.spawn(move || {
                    let mut count = 0;
                    for a in chunk {
                        verify(a, sets, small, &mut count)
                    }
                    count
                }));
            }
            jobs.into_iter().map(|j| j.join().unwrap()).sum()
        });
        println!("{} edges, {} verified", size / 2, count)
    }
}
