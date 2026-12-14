// Independent check by assigning one black vertex at a time.
use std::collections::{BTreeSet, HashMap};
type Set = u128;
#[derive(Clone, Copy)]
struct Node {
    used: Set,
    weight: u128,
    cuts: u32,
} // weight zero = can reach an earlier cut
#[derive(Clone, Copy, Ord, PartialOrd, Eq, PartialEq)]
struct Link(u32, u32, u8);

fn bit_iter(mut mask: Set) -> impl Iterator<Item = Set> {
    std::iter::from_fn(move || {
        if mask == 0 {
            return None;
        }
        let x = mask & mask.wrapping_neg();
        mask ^= x;
        Some(x)
    })
}
fn main() {
    let mode = std::env::args().nth(4);
    let masks = mode.as_deref() == Some("--fixed");
    let repeats = mode.as_deref() == Some("--repeats");
    let dims: Vec<usize> = std::env::args()
        .skip(1)
        .take(3)
        .map(|s| s.parse().unwrap())
        .collect();
    let (w, l, h) = (dims[0], dims[1], dims[2]);
    if masks {
        for line in std::io::stdin().lines() {
            let s = line.unwrap().parse().unwrap();
            check(w, l, h, Some(s), false);
        }
    } else {
        check(w, l, h, None, repeats);
    }
}
fn check(w: usize, l: usize, h: usize, fixed: Option<Set>, repeats: bool) {
    let mut seen = BTreeSet::new();
    let area = w * l;
    let xyz = |i: usize| [i % w, i / w % l, i / area];
    let black = |i: usize| xyz(i).iter().sum::<usize>() % 2 == 0;
    let depth = if fixed.is_some() { h } else { h + 1 };
    let sites = (0..depth * area)
        .filter(|&i| i / area != h - 1 || fixed.unwrap_or(0) >> (i % area) & 1 == 0);
    let white: Vec<_> = sites.clone().filter(|&i| !black(i)).collect();
    assert!(white.len() <= 128);
    let adjacent = |i: usize, j: usize| {
        xyz(i)
            .iter()
            .zip(xyz(j))
            .map(|(a, b)| a.abs_diff(b))
            .sum::<usize>()
            == 1
    };
    let mut blacks: Vec<_> = sites.filter(|&i| black(i)).collect();
    if fixed.is_some() {
        assert_eq!(white.len(), blacks.len());
        blacks.sort_by_key(|&i| (xyz(i)[1], xyz(i)[0], xyz(i)[2]));
    }
    let jobs: Vec<_> = blacks
        .into_iter()
        .map(|i| {
            let choices = white
                .iter()
                .enumerate()
                .filter(|&(_, &j)| adjacent(i, j))
                .map(|(k, _)| 1 << k)
                .sum::<Set>();
            (i / area, choices)
        })
        .collect();
    let mut states = vec![Node {
        used: 0,
        weight: 1,
        cuts: (1 << (h - 1)) - 1,
    }];
    let mut paths: Vec<Link> = vec![];
    let mut lower = 0;
    for (step, &(z, options)) in jobs.iter().enumerate() {
        if z == h {
            break;
        }
        // A white vertex whose last opportunity has passed must be covered.
        let mut together = [0u128; 128];
        let mut future = 0;
        for &(_, nb) in &jobs[step + 1..] {
            future |= nb;
            for u in bit_iter(nb) {
                together[u.trailing_zeros() as usize] |= nb;
            }
        }
        lower |= options;
        let need = lower & !future;
        let mut children = vec![];
        let mut first = vec![];
        for s in &states {
            first.push(children.len());
            for x in bit_iter(options & !s.used) {
                let used = s.used | x;
                if used & need == need {
                    let mut cuts = s.cuts;
                    if fixed.is_some() {
                        let other = white[x.trailing_zeros() as usize] / area;
                        if other != z {
                            cuts &= !(1 << z.min(other))
                        }
                    }
                    children.push(Node {
                        used,
                        weight: s.weight,
                        cuts,
                    })
                }
            }
        }
        first.push(children.len());
        let range = |p: u32| first[p as usize]..first[p as usize + 1];
        // Completing a path with this black vertex closes a 4- or 6-cycle.
        let mut graph = vec![vec![]; children.len()];
        // Every continuation of a resolved child already reaches a cut.
        let mut sinks = HashMap::<Set, usize>::new();
        for (i, c) in children.iter().enumerate() {
            if c.weight == 0 {
                if let Some(j) = sinks.insert(c.used, i) {
                    graph[i].push(j);
                    graph[j].push(i);
                }
            }
        }
        for &Link(a, b, _) in &paths {
            for i in range(a) {
                for j in range(b) {
                    if children[i].used == children[j].used {
                        graph[i].push(j);
                        graph[j].push(i)
                    }
                }
            }
        }
        let mut id = vec![u32::MAX; children.len()];
        let mut result = vec![];
        for i in 0..children.len() {
            if id[i] != u32::MAX {
                continue;
            }
            let label = result.len() as u32;
            let mut stack = vec![i];
            id[i] = label;
            let mut sum = 0;
            let mut cut = false;
            let mut cuts = 0;
            while let Some(j) = stack.pop() {
                cuts |= children[j].cuts;
                sum += children[j].weight;
                cut |= children[j].weight == 0;
                for &k in &graph[j] {
                    if id[k] == u32::MAX {
                        stack.push(k);
                        id[k] = label
                    }
                }
            }
            result.push(Node {
                used: children[i].used,
                weight: if cut { 0 } else { sum },
                cuts,
            });
        }
        let end = fixed.is_none() && jobs[step + 1].0 != z;
        if end {
            let boundary = (0..white.iter().filter(|&&i| i / area <= z).count())
                .map(|i| 1u128 << i)
                .sum::<Set>();
            let mut sets = BTreeSet::new();
            let mut at_height = BTreeSet::new();
            let (mut classes, mut count, mut full) = (0, 0, 0);
            for r in &mut result {
                if r.weight > 0 {
                    if repeats {
                        let holes = bit_iter(r.used ^ boundary)
                            .map(|bit| 1u128 << (white[bit.trailing_zeros() as usize] % area))
                            .sum::<u128>();
                        if seen.contains(&holes) {
                            println!("repeat {} {holes} {}", z + 1, r.weight);
                        }
                        at_height.insert(holes);
                    }
                    sets.insert(r.used);
                    classes += 1;
                    count += r.weight;
                    if r.used == boundary {
                        full += r.weight;
                        r.weight = 0
                    }
                }
            }
            seen.append(&mut at_height);
            println!(
                "h={} classes={classes} sets={} tilings={count} full={full}",
                z + 1,
                sets.len()
            );
            if count == full {
                return;
            }
        }
        let mut links = vec![];
        let mut emit = |i: usize, j: usize, d: u8| {
            let (a, b) = (id[i], id[j]);
            let (s, t) = (result[a as usize], result[b as usize]);
            if s.weight == 0 && t.weight == 0 {
                return;
            }
            let diff = s.used ^ t.used;
            if diff.count_ones() != 2 {
                return;
            }
            if d == 2 && together[diff.trailing_zeros() as usize] & (diff & (diff - 1)) == 0 {
                return;
            }
            links.push(Link(a.min(b), a.max(b), d))
        };
        for p in 0..states.len() as u32 {
            for i in range(p) {
                for j in i + 1..range(p).end {
                    emit(i, j, 1)
                }
            }
        }
        for Link(a, b, cost) in paths {
            for i in range(a) {
                for j in range(b) {
                    let x = children[i].used ^ states[a as usize].used;
                    let y = children[j].used ^ states[b as usize].used;
                    if x == y {
                        emit(i, j, cost)
                    } else if cost == 1 {
                        emit(i, j, 2)
                    }
                }
            }
        }
        links.sort_unstable();
        links.dedup_by_key(|e| (e.0, e.1));
        paths = links;
        states = result;
    }
    if let Some(mask) = fixed {
        let mut out: Vec<_> = states.iter().map(|s| (s.weight, s.cuts)).collect();
        out.sort_unstable();
        println!("{mask} {out:?}");
    }
}
