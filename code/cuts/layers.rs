use std::collections::{HashMap, HashSet};
type Mask = u32;
type Match = u64;
type Edit = (usize, usize); // label and target
#[derive(Default)]
struct State {
    holes: Mask,
    count: u128,
    edits: Vec<Edit>,
}
fn root(d: &mut [usize], mut x: usize) -> usize {
    while x != d[x] {
        d[x] = d[d[x]];
        x = d[x];
    }
    x
}
fn join(d: &mut [usize], a: usize, b: usize) {
    let a = root(d, a);
    let b = root(d, b);
    d[a.max(b)] = a.min(b)
}
fn list(free: Mask, adj: &[Vec<(Mask, Match)>], m: Match, out: &mut Vec<Match>) {
    if free == 0 {
        out.push(m);
        return;
    }
    let i = free.trailing_zeros() as usize;
    let rest = free & (free - 1);
    list(rest, adj, m, out);
    for &(bit, e) in &adj[i] {
        if bit & rest != 0 {
            list(rest ^ bit, adj, m | e, out)
        }
    }
}
// A planar state stores covered sites in 'holes'. Edits with the same
// label on opposite floors complete a vertical flip or trit.
fn plane(w: usize, n: usize) -> (Vec<State>, Vec<Vec<(Mask, Match)>>, HashMap<Match, usize>) {
    let mut adj = vec![vec![]; n];
    let mut edge = vec![vec![0; n]; n];
    let mut ends = vec![];
    let mut ops = vec![];
    for a in 0..n {
        for b in [a + 1, a + w] {
            if b >= n || b == a + 1 && b % w == 0 {
                continue;
            }
            let e = 1u64 << ends.len();
            adj[a].push((1 << b, e));
            ends.push((1 << a) | (1 << b));
            edge[a][b] = e;
            edge[b][a] = e;
            ops.push((e, 0, ops.len()));
            ops.push((0, e, ops.len()));
        }
    }
    let mut flips = vec![];
    for i in 0..n - w - 1 {
        if (i + 1) % w == 0 {
            continue;
        }
        let mut sq = [i, i + 1, i + w + 1, i + w];
        flips.push((
            edge[i][i + 1] | edge[i + w][i + w + 1],
            edge[i][i + w] | edge[i + 1][i + w + 1],
        ));
        for _ in 0..4 {
            let [a, b, c, d] = sq;
            let label = ops.len();
            ops.push((edge[a][b], edge[b][c], label));
            ops.push((edge[a][d], edge[d][c], label));
            sq.rotate_left(1);
        }
    }
    let mut ms = vec![];
    list((1 << n) - 1, &adj, 0, &mut ms);
    let mut index: HashMap<_, _> = ms.iter().enumerate().map(|(i, &m)| (m, i)).collect();
    let mut d: Vec<_> = (0..ms.len()).collect();
    for (i, &m) in ms.iter().enumerate() {
        for &(a, b) in &flips {
            if m & a == a {
                join(&mut d, i, index[&(m ^ a ^ b)])
            }
        }
    }
    let mut states = vec![];
    let mut ids = vec![0; ms.len()];
    for (i, &m) in ms.iter().enumerate() {
        let r = root(&mut d, i);
        if r == i {
            ids[i] = states.len();
            let mut covered = 0;
            for (j, &sites) in ends.iter().enumerate() {
                if m >> j & 1 != 0 {
                    covered |= sites
                }
            }
            states.push(State {
                holes: covered,
                ..Default::default()
            });
        }
        ids[i] = ids[r];
        states[ids[i]].count += 1;
        index.insert(m, ids[i]);
    }
    for &m in &ms {
        let s = &mut states[index[&m]];
        for &(a, b, l) in &ops {
            if m & a == a && m & b == 0 {
                if let Some(&to) = index.get(&(m ^ a ^ b)) {
                    s.edits.push((l, to))
                }
            }
        }
    }
    for s in &mut states {
        s.edits.sort_unstable();
        s.edits.dedup()
    }
    (states, adj, index)
}
fn main() {
    let fixed = std::env::args().nth(4).as_deref() == Some("--fixed");
    let repeats = std::env::args().nth(4).as_deref() == Some("--repeats");
    let a: Vec<usize> = std::env::args()
        .skip(1)
        .take(3)
        .map(|v| v.parse().unwrap())
        .collect();
    let (w, n) = (a[0], a[0] * if fixed { a[2] } else { a[1] });
    assert!(w >= 2 && n <= 25);
    let data = plane(w, n);
    if fixed {
        // Sweep along y, treating the specified holes as absent sites.
        for line in std::io::stdin().lines() {
            let mask: u128 = line.unwrap().parse().unwrap();
            let rows: Vec<_> = (0..a[1])
                .map(|y| (((mask >> (y * w)) as Mask) & ((1 << w) - 1)) << (n - w))
                .collect();
            sweep(n, &rows, &data, Some(mask), false);
        }
    } else {
        sweep(n, &vec![0; a[2]], &data, None, repeats);
    }
}
fn sweep(
    n: usize,
    missing: &[Mask],
    data: &(Vec<State>, Vec<Vec<(Mask, Match)>>, HashMap<Match, usize>),
    fixed: Option<u128>,
    repeats: bool,
) {
    let mut prior = HashSet::<Mask>::new();
    let all = (1 << n) - 1;
    let (plane, adj, index) = data;
    let mut old = vec![State {
        count: 1,
        ..Default::default()
    }];
    // Zero denotes any class which already reaches a cut.
    for (step, &absent) in missing.iter().enumerate() {
        let h = step + 1;
        let last = fixed.is_some() && h == missing.len();
        let mut rows = vec![];
        let mut offsets = vec![];
        let mut total = 1usize;
        for s in &old {
            let mut ms = vec![];
            if s.holes & absent == 0 {
                list(all ^ s.holes ^ absent, adj, 0, &mut ms);
            }
            let mut row: Vec<_> = ms
                .iter()
                .map(|m| index[m] as u32)
                .filter(|&p| !last || plane[p as usize].holes == all ^ s.holes ^ absent)
                .collect();
            row.sort_unstable();
            row.dedup();
            offsets.push(total);
            total += row.len();
            row.shrink_to_fit();
            rows.push(row);
        }
        let mut d: Vec<_> = (0..total).collect();
        let get = |q: usize, p: usize| {
            if q == usize::MAX {
                return 0;
            }
            let row = &rows[q];
            offsets[q] + row.binary_search(&(p as u32)).unwrap()
        };
        for (q, row) in rows.iter().enumerate() {
            for (pos, &pid) in row.iter().enumerate() {
                let p = pid as usize;
                let i = offsets[q] + pos;
                for &(l, r) in &plane[p].edits {
                    let es = &old[q].edits;
                    for &(k, t) in &es[es.partition_point(|e| e.0 < l)..] {
                        if k != l {
                            break;
                        }
                        join(&mut d, i, get(t, r));
                    }
                }
            }
        }
        let mut next = vec![];
        let mut labels = HashMap::new();
        let mut sets = HashSet::new();
        let mut full = 0;
        for (q, row) in rows.iter().enumerate() {
            for (pos, &pid) in row.iter().enumerate() {
                let p = pid as usize;
                let i = offsets[q] + pos;
                let r = root(&mut d, i);
                if r == 0 {
                    continue;
                }
                let holes = all ^ old[q].holes ^ plane[p].holes ^ absent;
                let id = *labels.entry(r).or_insert_with(|| {
                    sets.insert(holes);
                    next.push(State {
                        holes,
                        ..Default::default()
                    });
                    next.len() - 1
                });
                let state = &mut next[id];
                assert_eq!(state.holes, holes);
                state.count += old[q].count * plane[p].count;
                if last || (fixed.is_none() && holes == 0) {
                    full += old[q].count * plane[p].count;
                    continue;
                }
                for &(l, t) in &plane[p].edits {
                    if (old[q].holes | absent) & plane[t].holes == 0 {
                        let j = root(&mut d, get(q, t));
                        state.edits.push((l, j))
                    }
                }
                if state.edits.len() > 512 {
                    state.edits.sort_unstable();
                    state.edits.dedup()
                }
            }
        }
        if let Some(mask) = fixed {
            if last {
                let mut sizes: Vec<_> = next.iter().map(|s| s.count).collect();
                sizes.sort_unstable();
                println!("{mask} {sizes:?}");
                return;
            }
            for s in &mut next {
                s.edits.sort_unstable();
                s.edits.dedup();
                for (_, target) in &mut s.edits {
                    *target = labels[target];
                }
            }
            old = next;
            continue;
        }
        if repeats {
            for component in &next {
                if prior.contains(&component.holes) {
                    println!("repeat {h} {} {}", component.holes, component.count);
                }
            }
            prior.extend(&sets);
        }
        println!(
            "h={h} classes={} sets={} tilings={} full={full}",
            next.len(),
            sets.len(),
            next.iter().map(|s| s.count).sum::<u128>()
        );
        // Full prefixes resolve on the next extension. Retain links to them.
        let mut remap = vec![usize::MAX; next.len()];
        old = vec![];
        for (i, s) in next.into_iter().enumerate() {
            if s.holes != 0 {
                remap[i] = old.len();
                old.push(s)
            }
        }
        for s in &mut old {
            for (_, t) in &mut s.edits {
                *t = if *t == 0 {
                    usize::MAX
                } else {
                    remap[labels[t]]
                };
            }
            s.edits.sort_unstable();
            s.edits.dedup();
        }
        if old.is_empty() {
            break;
        }
    }
}
