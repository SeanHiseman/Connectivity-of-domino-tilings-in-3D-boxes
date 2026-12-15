// Projected partner arrays. A planar site is x + 64*y.
use std::collections::HashSet;
const D: [i16; 4] = [1, -1, 64, -64];
fn coordinate(z: i16, axis: i16) -> i16 {
    let y = (z + 32).div_euclid(64);
    axis.signum() * if axis.abs() == 1 { z - 64 * y } else { y }
}
fn dist(a: i16, b: i16) -> i16 {
    let n = (a - b).abs();
    let q = (n + 32) / 64;
    q + (n - 64 * q).abs()
}
fn pair(a: i16, b: i16) -> [i16; 2] {
    [a.min(b), a.max(b)]
}
fn canon(edges: &[[i16; 2]]) -> Vec<[i16; 2]> {
    let mut best = vec![];
    for dx in D {
        for dy in D {
            if dx.abs() == dy.abs() {
                continue;
            }
            let mut o = vec![];
            let turn = |n: i16| {
                let y = (n + 32).div_euclid(64);
                (n - 64 * y) * dx + y * dy
            };
            for &[a, b] in edges {
                o.push(pair(turn(a), turn(b)))
            }
            o.sort();
            let base = o[0][0];
            for e in &mut o {
                e[0] -= base;
                e[1] -= base;
            }
            if best.is_empty() || o < best {
                best = o
            }
        }
    }
    best
}

// Attach one disjoint edge at a prescribed minimum distance.
type Shape = Vec<[i16; 2]>;
fn extend(s: &Shape, min: i16, max: i16, out: &mut HashSet<Shape>) {
    let c: Vec<_> = s.iter().flatten().copied().collect();
    for &u in &c {
        for x in -max..=max {
            for y in -max..=max {
                let r = x.abs() + y.abs();
                if r < min || r > max {
                    continue;
                }
                let v = u + x + y * 64;
                for d in D {
                    if c.iter().any(|&z| dist(z, v) < r || dist(z, v + d) < r) {
                        continue;
                    }
                    let mut q = s.clone();
                    q.push(pair(v, v + d));
                    out.insert(canon(&q));
                }
            }
        }
    }
}

fn shapes(n: usize) -> HashSet<Shape> {
    let mut level = HashSet::from([vec![[0, 1]]]);
    for _ in 1..n {
        let mut next = HashSet::new();
        for s in &level {
            extend(s, 1, 1, &mut next)
        }
        level = next;
    }
    if n == 4 {
        let mut triples = shapes(3);
        for s in shapes(2) {
            extend(&s, 2, 3, &mut triples)
        }
        for s in triples {
            extend(&s, 2, 4, &mut level)
        }
        // Also generate two touching pairs at distance 2..5.
        let mut partial = HashSet::new();
        for s in shapes(2) {
            extend(&s, 2, 5, &mut partial)
        }
        for s in partial {
            extend(&s, 1, 1, &mut level)
        }
    }
    if n == 5 {
        // Grow the connected four or two pairs before attaching a singleton.
        let mut bases = HashSet::new();
        for s in shapes(3) {
            extend(&s, 1, 1, &mut bases)
        }
        let mut pair_plus_one = HashSet::new();
        for s in shapes(2) {
            extend(&s, 2, 3, &mut pair_plus_one)
        }
        for s in &pair_plus_one {
            extend(s, 1, 1, &mut bases)
        }
        for s in bases {
            extend(&s, 2, 4, &mut level)
        }

        // A last pair within three of a triple, or of a pair plus a singleton.
        let mut partial = HashSet::new();
        for s in shapes(3).iter().chain(&pair_plus_one) {
            extend(s, 2, 3, &mut partial)
        }
        for s in partial {
            extend(&s, 1, 1, &mut level)
        }
    }
    level
}

// Consecutive positions 2i and 2i+1 are mates in the middle.
// a[k][i] is the outer partner of c[i] on side k.
#[derive(Debug, Copy, Clone)]
struct State<const N: usize> {
    c: [i16; N],
    a: [[i16; N]; 2],
}
const NONE: i16 = -10000;
// For four edges, cache lower and upper bounds on the elimination
// round. The key includes the sites and both outer partner arrays.
thread_local! {
    static CACHE: std::cell::RefCell<std::collections::HashMap<Vec<i16>, (usize,usize)>> = Default::default();
}
impl<const N: usize> State<N> {
    fn valid(&self, i: usize) -> bool {
        let u = self.c[i];
        let v = self.c[i ^ 1];
        for k in 0..2 {
            let x = self.a[k][i];
            if x == NONE {
                continue;
            }
            if x == v {
                return false;
            }
            if x - u == u - v {
                continue;
            }
            let y = x + v - u;
            if self.a[k][i ^ 1] == y {
                return false;
            }
            let j = self.c.iter().position(|&z| z == x);
            if let Some(l) = j {
                if self.c[l ^ 1] == y {
                    return false;
                }
            }
            if self.a[1 - k][i ^ 1] == y && (j.is_none() || !self.c.contains(&y)) {
                return false;
            }
        }
        true
    }
    // Test the necessary cluster types before the next round.
    fn geom(&self) -> bool {
        let mut adj = [[99; 5]; 5];
        let mut deg = [0; 5];
        for i in 0..N / 2 {
            for j in 0..N / 2 {
                if i != j {
                    for &a in &self.c[2 * i..2 * i + 2] {
                        for &b in &self.c[2 * j..2 * j + 2] {
                            adj[i][j] = adj[i][j].min(dist(a, b));
                        }
                    }
                    if adj[i][j] == 1 {
                        deg[i] += 1;
                    }
                }
            }
        }
        if N == 10 {
            let mut isolated = None;
            for i in 0..5 {
                if deg[i] == 0 {
                    if isolated.is_some() {
                        return false;
                    }
                    isolated = Some(i);
                }
                if deg[i] == 1 {
                    let j = adj[i].iter().position(|&g| g == 1).unwrap();
                    if deg[j] == 1
                        && (0..5).all(|l| l == i || l == j || adj[i][l].min(adj[j][l]) >= 4)
                    {
                        return false;
                    }
                }
            }
            if let Some(i) = isolated {
                let x = |a: i16| a - 64 * (a + 32).div_euclid(64);
                let mid = |j: usize| {
                    let u = self.c[2 * j];
                    let v = self.c[2 * j + 1];
                    let xx = x(u) + x(v);
                    (xx, (u + v - xx) / 64)
                };
                let (a, b) = mid(i);
                // Doubled midpoint coordinates for the two diagonal witnesses.
                if ![-1, 1].iter().any(|&dir| {
                    [-1, 1].iter().all(|&sign| {
                        (0..5).any(|j| {
                            let (u, v) = mid(j);
                            sign * (u - a + dir * (v - b)) >= 4
                                && (u - a - dir * (v - b)).abs() <= 4
                        })
                    })
                }) {
                    return false;
                }
            }
            return true;
        }
        if N == 4 {
            return deg[0] == 1;
        }
        if N == 6 {
            // Also allow a pair and one isolated edge within distance three.
            return deg[..3].iter().any(|&d| d > 0)
                && adj[..3].iter().all(|row| row.iter().any(|&g| g <= 3));
        }
        // For four, keep groups that have not yet dispersed or split
        // into smaller groups covered by the pair or triple tests.
        let count = deg[..4].iter().filter(|&&x| x == 0).count();
        if count > 2 {
            return false;
        }
        if count == 2
            && !(0..4).any(|i| deg[i] == 0 && (0..4).any(|j| deg[j] == 1 && adj[i][j] <= 3))
        {
            return false;
        }
        if (0..4).any(|i| deg[i] == 0 && adj[i].iter().all(|&g| g > 4)) {
            return false;
        }
        if deg[..4] == [1; 4] && adj.iter().flatten().all(|&n| n == 1 || n > 5) {
            return false;
        }
        true
    }
    // For every pivot at least one possible continuation must survive.
    fn live(&self, n: usize, outside: &[i16]) -> bool {
        if N != 8 || n <= 1 {
            return self.search(n, outside);
        }
        let key: Vec<_> = self
            .c
            .iter()
            .chain(self.a.iter().flatten())
            .copied()
            .collect();
        if let Some((lo, hi)) = CACHE.with(|c| c.borrow().get(&key).copied()) {
            if lo >= n {
                return true;
            }
            if hi <= n {
                return false;
            }
        }
        let res = self.search(n, outside);
        CACHE.with(|c| {
            let mut c = c.borrow_mut();
            if c.len() > 500000 {
                c.clear()
            }
            let b = c.entry(key).or_insert((0, usize::MAX));
            if res {
                b.0 = n
            } else {
                b.1 = n
            }
        });
        res
    }
    fn search(&self, n: usize, outside: &[i16]) -> bool {
        let c = self.c;
        // When testing a pair in isolation, contact ends the local test successfully.
        if N == 4 && c.iter().any(|&u| outside.iter().any(|&v| dist(u, v) <= 1)) {
            return true;
        }
        // For three, outside contains the initial sites. Permit escape
        // at radius four, or if a residual pair would be too far out.
        if N == 6 && c.iter().any(|&u| outside.iter().all(|&v| dist(u, v) >= 4)) {
            return true;
        }
        if !(0..N).all(|i| self.valid(i)) {
            return false;
        }
        if !self.geom() {
            if N == 6 {
                return (0..6).any(|i| {
                    (0..6).any(|j| i / 2 != j / 2 && dist(c[i], c[j]) == 1)
                        && [i, i ^ 1]
                            .iter()
                            .any(|&l| outside.iter().all(|&z| dist(z, c[l]) > 1))
                });
            }
            return false;
        }
        n == 0 || self.continues(|p| p.live(n - 1, outside))
    }
    // Every move needs at least one allowed observation.
    fn continues(&self, mut next: impl FnMut(&Self) -> bool) -> bool {
        let c = self.c;
        let a = self.a;
        for i in 0..N {
            let u = c[i];
            let v = c[i ^ 1];
            for k in 0..2 {
                let x = a[k][i];
                if x - u == u - v {
                    continue;
                }
                let y = x + v - u;
                if a[k].contains(&y) || c.contains(&y) {
                    continue;
                }
                let mut p = *self;
                p.c[i] = y;
                // The arm formerly joining u to x now joins y to x.
                for j in 0..N {
                    if p.a[k][j] == u {
                        p.a[k][j] = y;
                    }
                }
                if let Some(j) = a[1 - k].iter().position(|&z| z == y) {
                    p.a[1 - k][i] = c[j];
                    if !next(&p) {
                        return false;
                    }
                } else if !D.iter().any(|&d| {
                    let z = y + d;
                    if c.contains(&z) || a[0].contains(&z) || a[1].contains(&z) {
                        return false;
                    }
                    p.a[1 - k][i] = z;
                    next(&p)
                }) {
                    return false;
                }
            }
        }
        for i in 0..N {
            for j in i + 1..N {
                if dist(c[i], c[j]) != 1 {
                    continue;
                }
                if c[i ^ 1] - c[i] == c[j ^ 1] - c[j] && i % 2 == 0 {
                    let mut p = *self;
                    p.c.swap(i ^ 1, j);
                    for l in &mut p.a {
                        l.swap(i ^ 1, j)
                    }
                    if !next(&p) {
                        return false;
                    }
                }
                for k in 0..2 {
                    if a[k][i] - c[i] == a[k][j] - c[j] {
                        let mut p = *self;
                        p.a[k][i] = c[j];
                        p.a[k][j] = c[i];
                        for l in 0..N {
                            if c[l] == a[k][i] {
                                p.a[k][l] = a[k][j]
                            }
                            if c[l] == a[k][j] {
                                p.a[k][l] = a[k][i]
                            }
                        }
                        if !next(&p) {
                            return false;
                        }
                    }
                }
            }
        }
        true
    }
    // The exterior of the selection begins at the given projected coordinate.
    fn separated(&self, normal: i16, limit: i16, depth: usize) -> bool {
        let proj = |z| coordinate(z, normal);
        if self.c.iter().any(|&u| proj(u) >= limit - 1) {
            return true;
        }
        if !(0..N).all(|i| self.valid(i)) {
            return false;
        }
        let mut contact = false;
        for i in (0..N).step_by(2) {
            let other = |j: usize| j / 2 != i / 2;
            if (0..N)
                .any(|j| other(j) && [i, i + 1].iter().any(|&l| dist(self.c[l], self.c[j]) == 1))
            {
                contact = true;
                continue;
            }
            // A singleton moving away from the exterior must have a witness.
            let center = self.c[i] + self.c[i + 1];
            let d = self.c[i + 1] - self.c[i];
            let a = self.a[0][i] - self.c[i];
            let arm = if a == -d { self.a[1][i] - self.c[i] } else { a };
            let transverse = if normal.abs() == 1 { 64 } else { 1 };
            let sign = proj(d + arm) * coordinate(d + arm, transverse);
            if !(0..N).any(|j| {
                let delta = 2 * self.c[j] - center;
                let (x, y) = (proj(delta), coordinate(delta, transverse));
                other(j) && -x - sign * y >= 5 && (x - sign * y).abs() <= 3
            }) {
                return false;
            }
        }
        contact && (depth == 0 || self.continues(|p| p.separated(normal, limit, depth - 1)))
    }
    fn check_separators(&self) {
        for normal in D {
            let high = self.c.iter().map(|&z| coordinate(z, normal)).max().unwrap();
            // A gap of two is possible only in a single column parallel to the cut.
            let aligned = self.c.iter().all(|&z| coordinate(z, normal) == high);
            let limit = high + if aligned { 3 } else { 2 };
            assert!(
                !self.separated(normal, limit, 7),
                "{:?}, normal {}",
                self,
                normal
            );
        }
    }
    // Test a completed pair before filling the remaining partners.
    fn pair_can_escape(&self, i: usize) -> bool {
        let group = i..i + 4;
        let outside: Vec<_> = (0..N)
            .filter(|l| !group.contains(l))
            .map(|j| self.c[j])
            .collect();
        let mut p = State {
            c: [0; 4],
            a: [[NONE; 4]; 2],
        };
        p.c.copy_from_slice(&self.c[group.clone()]);
        for k in 0..2 {
            p.a[k].copy_from_slice(&self.a[k][group.clone()]);
        }
        if !p.geom()
            || p.c
                .iter()
                .any(|&x| outside.iter().any(|&y| dist(x, y) == 1))
        {
            return true;
        }
        p.live(4, &outside)
    }
    fn fill(&mut self, n: usize, depth: usize, ct: &mut usize) {
        let check_four = N == 8
            && n == 8
            && (4..8).all(|i| (0..8).all(|j| i / 2 == j / 2 || dist(self.c[i], self.c[j]) >= 2));
        let check_five = N == 10 && (n == 8 || n == 16);
        if (check_four || check_five) && !self.pair_can_escape(n / 2 - 4) {
            return;
        }
        if n == 2 * N {
            *ct += 1;
            if N == 4 || N == 6 {
                self.check_separators()
            }
            // The extra escape condition proves the uniform pair bound.
            let mut wall = vec![];
            if N == 4 {
                for &u in &self.c {
                    for x in -4i16..=4 {
                        for y in [4 - x.abs(), x.abs() - 4] {
                            let z = u + x + y * 64;
                            if self.c.iter().all(|&v| dist(z, v) >= 4) {
                                wall.push(z)
                            }
                        }
                    }
                }
            }
            if self.live(depth, if N == 6 { &self.c } else { &wall }) {
                panic!("survival {:?}", self)
            }
            return;
        }
        let i = n / 2;
        let k = n % 2;
        if self.a[k][i] != NONE {
            self.fill(n + 1, depth, ct);
            return;
        }
        for d in D {
            let v = self.c[i] + d;
            let j = self.c.iter().position(|&z| z == v);
            if let Some(l) = j {
                if self.a[k][l] != NONE {
                    continue;
                }
                self.a[k][l] = self.c[i];
            } else if self.a[0].contains(&v) || self.a[1].contains(&v) {
                continue;
            }
            self.a[k][i] = v;
            if self.valid(i) && j.map_or(true, |l| self.valid(l)) {
                self.fill(n + 1, depth, ct)
            }
            self.a[k][i] = NONE;
            if let Some(l) = j {
                self.a[k][l] = NONE
            }
        }
    }
}
fn verify<const N: usize>(depth: usize) {
    let mut count = 0;
    let mut candidates = shapes(N / 2);
    if N == 6 {
        for pair in shapes(2) {
            extend(&pair, 2, 3, &mut candidates);
        }
    }
    for mut m in candidates {
        // Put components of size two first for early rejection.
        if N >= 8 {
            let edges = m.clone();
            let neighbors = |e: &[i16; 2]| {
                edges
                    .iter()
                    .filter(|f| *f != e && f.iter().any(|&u| e.iter().any(|&v| dist(u, v) == 1)))
                    .collect::<Vec<_>>()
            };
            m.sort_by_key(|e| {
                let f = neighbors(e);
                if f.len() == 1 && neighbors(f[0]).len() == 1 {
                    (0, e[0].min(f[0][0]))
                } else {
                    (1, e[0])
                }
            });
        }
        let mut s = State {
            c: [0; N],
            a: [[NONE; N]; 2],
        };
        for (i, x) in m.iter().flatten().enumerate() {
            s.c[i] = *x;
        }
        if s.geom() {
            s.fill(0, depth, &mut count)
        }
    }
    println!("{} edges, {} initial records eliminated", N / 2, count);
}

fn main() {
    verify::<4>(4);
    verify::<6>(8);
    verify::<8>(10);
    verify::<10>(6);
}
