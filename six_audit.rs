// Site-set check for the six-domino step.
#![allow(dead_code)]
mod audit {
    include!("middle_audit.rs");

    // The two coordinates of each difference can be decoded independently
    // because all horizontal spans, including the seven moves, are below 32.
    fn spread(a: &[Site]) -> i32 {
        let mut v = 0;
        for (i, &u) in a.iter().enumerate() {
            for &w in &a[..i] {
                let (x, y) = xy(u - w);
                v += (x * x + y * y) as i32;
            }
        }
        v
    }
    fn inside(a: &[Site], u: Site) -> bool {
        let (x, y) = xy(u);
        a.iter().any(|&z| xy(z).0 <= x)
            && a.iter().any(|&z| xy(z).0 >= x)
            && a.iter().any(|&z| xy(z).1 <= y)
            && a.iter().any(|&z| xy(z).1 >= y)
    }
    fn feasible(a: &[Site]) -> bool {
        let parts = components(a);
        let core: Vec<_> = parts
            .iter()
            .filter(|p| p.len() > 2)
            .flatten()
            .copied()
            .collect();
        core.len() >= 8
            && parts
                .iter()
                .filter(|p| p.len() == 2)
                .flatten()
                .all(|&u| inside(&core, u))
    }
    // A proposed contact is an escape even if the proposed board is illegal.
    fn survives(p: &Board, rounds: u8, external: &[Site], bound: i32) -> bool {
        let mut a: Vec<_> = p[0].iter().flat_map(|e| [e.0, e.1]).collect();
        if !external.is_empty() && sep(&a, external, 0) < 2 {
            return true;
        }
        if !ok(p) {
            return false;
        }
        a.extend(external);
        if spread(&a) > bound || !feasible(&a) {
            return false;
        }
        rounds == 0 || each_move(p, |next| survives(next, rounds - 1, external, bound))
    }
    fn test(p: &Board, bound: i32) {
        if each_move(p, |q| survives(q, 0, &[], bound))
            && each_move(p, |q| survives(q, 2, &[], bound))
        {
            assert!(!each_move(p, |q| survives(q, 6, &[], bound)), "{:?}", p);
        }
    }
    fn combine(v: &[Vec<Board>], s: &mut Board, bound: i32) {
        if v.is_empty() {
            test(s, bound);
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
            combine(&v[1..], s, bound);
            for k in 0..3 {
                let n = s[k].len() - t[k].len();
                s[k].truncate(n)
            }
        }
    }
    fn check(a: &[Site]) {
        let blank = || [vec![], vec![], vec![]];
        let bound = spread(a) + 63;
        let parts = components(a);
        if parts.len() == 1 {
            covers(a, &mut blank(), 0, &mut |p| test(p, bound));
            return;
        }
        let mut arrays = vec![];
        for g in parts {
            let rest: Vec<_> = a.iter().copied().filter(|u| !g.contains(u)).collect();
            let mut choices = vec![];
            covers(&g, &mut blank(), 0, &mut |p| {
                if each_move(p, |q| survives(q, 0, &rest, bound))
                    && each_move(p, |q| survives(q, 2, &rest, bound))
                {
                    choices.push(p.clone())
                }
            });
            if choices.is_empty() {
                return;
            }
            arrays.push(choices);
        }
        combine(&arrays, &mut blank(), bound);
    }

    fn lines(a: &[Site]) -> bool {
        for axis in [1, 64] {
            let mut v = [0; 12];
            for (i, &z) in a.iter().enumerate() {
                let (x, y) = xy(z);
                v[i] = if axis == 1 { x } else { y };
            }
            v.sort_unstable();
            for i in 1..12 {
                if v[i] == v[i - 1] + 2 {
                    let left = i <= 6;
                    if (left && (i < 4 || v[0] != v[i - 1])) || (!left && (i > 8 || v[i] != v[11]))
                    {
                        return false;
                    }
                } else if v[i] > v[i - 1] + 2 {
                    return false;
                }
            }
        }
        true
    }
    fn attach(
        a: &mut Vec<Site>,
        parts: &[usize],
        sets: &[Vec<Vec<Site>>],
        out: &mut HashSet<Vec<Site>>,
    ) {
        if parts.is_empty() {
            if lines(a) && feasible(a) {
                out.insert(canonical(&normalize(a.clone())));
            }
            return;
        }
        let n = a.len();
        let k = parts[0];
        // The first site of a singleton is inside the existing site rectangle.
        // No origin can differ by more than eleven in either coordinate.
        let mut xmin = -11;
        let mut xmax = 11;
        let mut ymin = -11;
        let mut ymax = 11;
        if k == 1 {
            xmin = a.iter().map(|&z| xy(z).0).min().unwrap();
            xmax = a.iter().map(|&z| xy(z).0).max().unwrap();
            ymin = a.iter().map(|&z| xy(z).1).min().unwrap();
            ymax = a.iter().map(|&z| xy(z).1).max().unwrap();
            // Apart from the positions next to the two extreme lines, every
            // intervening coordinate must be occupied in the finished set.
            let missing_x = (xmin + 2..xmax - 1)
                .filter(|&x| !a.iter().any(|&z| xy(z).0 == x))
                .count();
            let missing_y = (ymin + 2..ymax - 1)
                .filter(|&y| !a.iter().any(|&z| xy(z).1 == y))
                .count();
            if missing_x.max(missing_y) > 12 - n {
                return;
            }
        }
        for c in &sets[k] {
            for x in xmin..=xmax {
                for y in ymin..=ymax {
                    let u = x + y * 64;

                    if c.iter().any(|&w| a.iter().any(|&z| gap(w + u, z) < 2)) {
                        continue;
                    }
                    a.extend(c.iter().map(|z| z + u));
                    attach(a, &parts[1..], sets, out);
                    a.truncate(n);
                }
            }
        }
    }
    pub fn run() {
        let mut sets = vec![vec![]];
        for n in 1..=6 {
            sets.push(
                animals(2 * n)
                    .into_iter()
                    .filter(|a| components(a).len() == 1)
                    .collect::<Vec<_>>(),
            );
        }
        for sizes in [
            &[6][..],
            &[5, 1],
            &[4, 2],
            &[3, 3],
            &[4, 1, 1],
            &[3, 2, 1],
            &[2, 2, 1, 1],
            &[2, 2, 2],
        ] {
            let mut todo = HashSet::new();
            for g in &sets[sizes[0]] {
                if *g == canonical(g) {
                    attach(&mut g.clone(), &sizes[1..], &sets, &mut todo);
                }
            }

            let tasks = todo.into_iter().collect::<Vec<_>>();
            std::thread::scope(|scope| {
                for batch in tasks.chunks(tasks.len().div_ceil(8).max(1)) {
                    scope.spawn(move || {
                        for a in batch {
                            check(a)
                        }
                    });
                }
            });
            println!("verified {:?} ({} initial site sets)", sizes, tasks.len());
        }
    }
}
fn main() {
    audit::run()
}
