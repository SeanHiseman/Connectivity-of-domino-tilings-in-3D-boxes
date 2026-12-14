// Partner-array check of the six-domino step.
#![allow(dead_code)]
mod primary {
    include!("middle.rs");

    fn connected(n: usize) -> HashSet<Shape> {
        let mut level = HashSet::from([vec![[0, 1]]]);
        for _ in 1..n {
            let mut next = HashSet::new();
            for s in &level {
                extend(s, 1, 1, &mut next)
            }
            level = next;
        }
        level
    }

    fn point(z: i16) -> (i16, i16) {
        (coordinate(z, 1), coordinate(z, 64))
    }
    fn energy(c: &[i16]) -> i32 {
        let (mut a, mut b, mut s) = (0i32, 0i32, 0i32);
        for &u in c {
            let (x, y) = point(u);
            a += x as i32;
            b += y as i32;
            s += (x * x + y * y) as i32;
        }
        12 * s - a * a - b * b
    }
    // Cluster sizes and witness restrictions on middle sites.
    fn admissible(c: &[i16]) -> bool {
        let mut n = 0;
        for i in 0..6 {
            if (0..12)
                .any(|j| j / 2 != i && (dist(c[2 * i], c[j]) == 1 || dist(c[2 * i + 1], c[j]) == 1))
            {
                continue;
            }
            n += 1;
            if n > 2 {
                return false;
            }
            let (a, b) = point(c[2 * i]);
            let (u, v) = point(c[2 * i + 1]);
            if ![-1, 1].iter().any(|&sign| {
                let mut lo = false;
                let mut hi = false;
                for &z in c {
                    let (x, y) = point(z);
                    let dx = 2 * x - a - u;
                    let dy = sign * (2 * y - b - v);
                    if (dx - dy).abs() <= 3 {
                        lo |= dx + dy <= -5;
                        hi |= dx + dy >= 5;
                    }
                }
                lo && hi
            }) {
                return false;
            }
        }
        true
    }
    impl<const N: usize> State<N> {
        fn walk(&mut self, n: usize, cb: &mut impl FnMut(&Self)) {
            if n == 2 * N {
                cb(self);
                return;
            }

            let i = n / 2;
            let k = n % 2;
            if self.a[k][i] != NONE {
                self.walk(n + 1, cb);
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
                    self.walk(n + 1, cb)
                }
                self.a[k][i] = NONE;
                if let Some(l) = j {
                    self.a[k][l] = NONE
                }
            }
        }

        // With only one cluster assigned, approaching another cluster is
        // permanent survival, checked before the ordinary validity tests.
        fn holds(&self, steps: usize, rest: &[i16], limit: i32) -> bool {
            if !rest.is_empty()
                && self
                    .c
                    .iter()
                    .any(|&u| rest.iter().any(|&v| dist(u, v) == 1))
            {
                return true;
            }
            if !(0..N).all(|i| self.valid(i)) {
                return false;
            }
            let mut c = [0; 12];
            c[..N].copy_from_slice(&self.c);
            c[N..].copy_from_slice(rest);
            if energy(&c) >= limit + 64 || !admissible(&c) {
                return false;
            }
            steps == 0 || self.continues(|p| p.holds(steps - 1, rest, limit))
        }
    }
    // Test shallow depths first to avoid branching on an already lost move.
    fn full(s: &State<12>, limit: i32) {
        for d in [0, 2, 6] {
            if !s.continues(|p| p.holds(d, &[], limit)) {
                return;
            }
        }
        panic!("survivor {:?}", s)
    }
    fn six(s: &Shape) {
        let mut p = State {
            c: [0; 12],
            a: [[NONE; 12]; 2],
        };
        for (i, &u) in s.iter().flatten().enumerate() {
            p.c[i] = u;
        }
        let limit = energy(&p.c);
        p.walk(0, &mut |q| full(q, limit))
    }
    fn run_all<T: Sync>(list: &[T], f: impl Fn(&T) + Sync) {
        let index = std::sync::atomic::AtomicUsize::new(0);
        std::thread::scope(|s| {
            for _ in 0..7 {
                s.spawn(|| {
                    while let Some(t) =
                        list.get(index.fetch_add(1, std::sync::atomic::Ordering::Relaxed))
                    {
                        f(t)
                    }
                });
            }
        });
    }
    fn variants(k: usize) -> Vec<Vec<i16>> {
        let mut seen = HashSet::new();
        for s in connected(k) {
            for x in D {
                for y in D {
                    if x.abs() == y.abs() {
                        continue;
                    }
                    let mut w = vec![];
                    let turn = |z| coordinate(z, 1) * x + coordinate(z, 64) * y;
                    for &[a, b] in &s {
                        w.push(pair(turn(a), turn(b)))
                    }
                    w.sort_unstable();
                    let base = w[0][0];
                    seen.insert(w.iter().flatten().map(|u| u - base).collect::<Vec<_>>());
                }
            }
        }
        seen.into_iter().collect()
    }
    fn span(c: &[i16], d: i16) -> (i16, i16) {
        let f = |&z| coordinate(z, d);
        (
            c.iter().map(f).min().unwrap(),
            c.iter().map(f).max().unwrap(),
        )
    }
    // In a projection any empty position between sites separates an extreme
    // column of at least four sites from the rest, with just one empty column.
    fn projection(c: &[i16], d: i16) -> bool {
        let mut m = 0u32;
        for &z in c {
            m |= 1u32 << (coordinate(z, d) + 12);
        }
        m >>= m.trailing_zeros();
        if m & 2 == 0 && m > 1 {
            let a = span(c, d).0;
            if m & 4 == 0 || c.iter().filter(|&&z| coordinate(z, d) == a).count() < 4 {
                return false;
            }
            m >>= 2;
        }
        if (m + 1).is_power_of_two() {
            return true;
        }
        // A single remaining hole must sit just below the highest bit.
        let top = 1u32 << (31 - m.leading_zeros());
        let a = span(c, d).1;
        m == top + top / 2 - 1 && c.iter().filter(|&&z| coordinate(z, d) == a).count() >= 4
    }
    fn placements(
        start: &[i16],
        sizes: &[usize],
        pool: &[Vec<Vec<i16>>],
        cb: &mut impl FnMut(&[i16]),
    ) {
        if sizes.is_empty() {
            if admissible(start) {
                cb(start)
            }
            return;
        }
        let mut q = [0; 12];
        let n = start.len();
        q[..n].copy_from_slice(start);
        let k = sizes[0];
        for v in &pool[k] {
            let m = n + 2 * k;
            let mut shifts = |d| {
                let (a, b) = span(start, d);
                let (l, r) = if k == 1 { (a, b) } else { (b - 11, a + 11) };
                let (u, w) = span(v, d);
                (l - u..=r - w)
                    .filter(|&delta| {
                        for i in 0..2 * k {
                            q[n + i] = v[i] + d * delta;
                        }
                        m < 12 || projection(&q, d)
                    })
                    .collect::<Vec<_>>()
            };
            let xs = shifts(1);
            let ys = shifts(64);
            for x in xs {
                for &y in &ys {
                    let u = x + 64 * y;
                    if start.iter().any(|&z| v.iter().any(|&p| dist(z, p + u) < 2)) {
                        continue;
                    }
                    for i in 0..2 * k {
                        q[n + i] = v[i] + u;
                    }
                    placements(&q[..m], &sizes[1..], pool, cb)
                }
            }
        }
    }
    // Test a cluster before joining it to the other assignments.
    type Arms = [[i16; 12]; 2];
    fn options<const N: usize>(c: &[i16; 12], i: usize, limit: i32) -> Vec<Arms> {
        let mut p = State {
            c: [0; N],
            a: [[NONE; N]; 2],
        };
        p.c.copy_from_slice(&c[i..i + N]);
        let mut rest = vec![];
        rest.extend(&c[..i]);
        rest.extend(&c[i + N..]);
        let mut choices = vec![];
        p.walk(0, &mut |q| {
            if !q.continues(|s| s.holds(0, &rest, limit)) {
                return;
            }
            if !q.continues(|s| s.holds(2, &rest, limit)) {
                return;
            }
            let mut a = [[NONE; 12]; 2];
            for k in 0..2 {
                a[k][i..i + N].copy_from_slice(&q.a[k])
            }
            choices.push(a);
        });
        choices
    }
    fn merge(p: &mut State<12>, groups: &[(usize, usize, Vec<Arms>)], limit: i32) {
        let Some(((i, n, choices), tail)) = groups.split_first() else {
            full(p, limit);
            return;
        };
        for a in choices {
            if a.iter().any(|l| {
                l[*i..i + n]
                    .iter()
                    .any(|v| p.a[0].contains(v) || p.a[1].contains(v))
            }) {
                continue;
            }
            for k in 0..2 {
                p.a[k][*i..i + n].copy_from_slice(&a[k][*i..i + n]);
            }
            merge(p, tail, limit);
            for k in 0..2 {
                p.a[k][*i..i + n].fill(NONE);
            }
        }
    }
    fn join(c: [i16; 12], sizes: &[usize]) {
        let mut end = 12;
        let limit = energy(&c);
        let mut all = vec![];
        for &j in sizes.iter().rev() {
            end -= 2 * j;
            let v = match j {
                1 => options::<2>(&c, end, limit),
                2 => options::<4>(&c, end, limit),
                3 => options::<6>(&c, end, limit),
                4 => options::<8>(&c, end, limit),
                5 => options::<10>(&c, end, limit),
                _ => unreachable!(),
            };
            if v.is_empty() {
                return;
            }
            all.push((end, 2 * j, v));
        }
        merge(
            &mut State {
                c,
                a: [[NONE; 12]; 2],
            },
            &all,
            limit,
        )
    }
    fn cases(sizes: &[usize]) {
        let pool: Vec<_> = (0..=3)
            .map(|n| {
                if sizes[1..].contains(&n) {
                    variants(n)
                } else {
                    vec![]
                }
            })
            .collect();
        let mut shapes = Vec::new();
        for s in connected(sizes[0]) {
            let sites = s.iter().flatten().copied().collect::<Vec<_>>();
            placements(&sites, &sizes[1..], &pool, &mut |c| {
                shapes.push(<[i16; 12]>::try_from(c).unwrap())
            });
        }
        run_all(&shapes, |&c| join(c, sizes));
        println!("verified {:?} ({} initial matchings)", sizes, shapes.len());
    }
    pub fn run() {
        run_all(&connected(6).into_iter().collect::<Vec<_>>(), six);
        println!("verified [6]");
        for parts in [
            &[5, 1][..],
            &[4, 2],
            &[3, 3],
            &[4, 1, 1],
            &[3, 2, 1],
            &[2, 2, 1, 1],
            &[2, 2, 2],
        ] {
            cases(parts)
        }
    }
}
fn main() {
    primary::run()
}
