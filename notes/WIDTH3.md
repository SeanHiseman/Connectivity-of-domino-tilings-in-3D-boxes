# Compression on every 3×b base

2026-12-22. Hand proof (§1–§4), no outside review. Run the programs from `code/width/`.

Notation as in [COMPRESSION](COMPRESSION.md): the base is a×b, the floors are 1, …, n, Q_n(V) is the a×b×n box without its top cells over V, t = ⌊(a+b−1)/2⌋, and a floor is idle if it has no horizontal domino. E(n) says that, for every V, every tiling of Q_n(V) reaches by flips and trits one whose top floor is idle.

**Result.** Over 3×b, every tiling of every Q_n(V) reaches one with no horizontal domino above floor h = ⌊(b+3)/2⌋. So **E(n) holds for all n ≥ h+1**, and h+1 ≤ b for b ≥ 4.
* For even b, h = t, so this is the sharp height t+1. For odd b it is one floor above it.
* The order is the one of the 2×b proof ([COMPRESSION](COMPRESSION.md), §3): dominoes along the long side first, rungs second. Twelve rules of at most five moves suffice.
* Boxes with a side of length three were known to be connected ([HEIGHT3](HEIGHT3.md)). New is the statement for every set V of missing top cells, with an explicit height.

## 1. Setting

Columns 0, 1, 2 and rows 0, …, b−1. All dominoes carry their floor as an index.
* Y(x,r)_f is the y-domino in column x on rows r, r+1. A(r)_f and B(r)_f are the rungs in row r on columns 0,1 and 1,2.
* A cell on floor f is covered **from below** by a vertical on floors f−1, f, and **from above** by a vertical on f, f+1.
* x and u always are adjacent columns, and xu(r) is the rung between them in row r.

Order tilings by (Y, X): Y is the sum of the floors of all y-dominoes, X the same for rungs. Both reflections of the base keep the order, so every rule and statement also holds reflected.

**The twelve rules.** Each lowers (Y, X) on every floor. The last column says what the tiling must contain.

| | Rule | Moves | Contains |
|---|---|---:|---|
| 1 | double | 1 | the same edge on floors f−1 and f |
| 2 | parallel | 1 | Y(x,r)_f and Y(u,r)_f |
| 3 | trit | 1 | Y(x,r)_f; on floor f−1 the rung xu in one of its rows, and u in its other row from above |
| 4 | sink | 2 | any horizontal domino on floor f; both cells under it from below |
| 5 | two verticals beside | 2 | Y(x,r)_f; on floor f−1 (u,r) and (u,r+1) from above |
| 6 | two rungs below | 2 | Y(x,r)_f; xu(r), xu(r+1) on floor f−1 |
| 7 | side sink | 2 | Y(x,r)_f; on floor f−1 (x,r) from below and xu(r+1); Y(u,r)_{f−2} |
| 8 | corner sink | 3 | Y(x,r)_f; on floor f−1 (x,r) from below, (u,r) from below, and xu(r+1) |
| 9 | fork | 3 | Y(0,r)_f; A(r), B(r+1) on floor f−1; (1,r+1), (2,r+1) on floor f from above |
| 10 | fork with a vertical | 4 | Y(0,r)_f; B(r)_{f−1}; on floor f (1,r+1) from below, (1,r) and (2,r) from above |
| 11 | zigzag | 4 | Y(1,r)_f, Y(1,r)_{f−2}; on floor f−1 B(r), A(r+1), and (0,r), (2,r+1) from below |
| 12 | staircase | 5 | Y(x,r)_f; on floor f−1 (x,r) from below and Y(x,r+1); xu(r+1)_{f−2}; (u,r+1), (u,r+2) on floor f−1 from above |

The results of the rules are listed in [width3_check.py](../code/width/width3_check.py). For example, rule 9 ends with Y(1,r)_{f−1}, A(r+1)_f, B(r+1)_{f+1} and verticals, so Y falls by 1.

A tiling is **stuck** if no rule applies, also reflected.

**Full.** A y-domino Y(x,r)_f with f ≥ 2 is full if Y(x,r−1) and Y(x,r+1) lie on floor f−1. A rung xu(r)_f with f ≥ 2 is full if two y-dominoes of columns x and u lie on floor f−1, cover row r and leave it in opposite directions. On floor 1 every domino is full.

**Cone Lemma.** In a stuck tiling let e be a horizontal domino on floor w ≥ 2.
* **(T)** What lies under e:
  * e = Y(0,r): **O1** Y(0,r−1), Y(0,r+1); or **O2** A(r), Y(0,r+1), or its mirror image Y(0,r−1), A(r+1).
  * e = Y(1,r): **M1** Y(1,r−1), Y(1,r+1); or **M2** B(r), A(r+1), or A(r), B(r+1).
  * e = A(r): **R1** e is full; or **R2** B(r) lies under its middle cell.
* **(F)** All horizontal dominoes directly under e are full.
* **(C)** If e = Y(x,r), then (u,r) and (u,r+1) on floor w−1 are not covered from below.

Induction on w. Assume the lemma on all floors below w.

## 2. Two lemmas on the floors below w

Let d be a y-domino on floor v with 2 ≤ v < w. (T) and (C) hold on floor v, and all cells of floor v are covered. "Under" means on floor v−1.

**Lemma 1.** Let d = Y(0,r)_v lie on A(r) and Y(0,r+1). Then
* (a) B(r+1) lies on floor v−1;
* (b) (1,r+1) on floor v is covered from above;
* (c) Y(2,r) lies on floor v. In particular B(r)_v does not;
* (d) (1,r) on floor v is covered from above or by Y(1,r−1).

*Proof.*
* (a) Look at (1,r+1) on floor v−1. From above: rule 3. From below: (C). Y(1,r+1): rule 2 with Y(0,r+1). Its neighbours (1,r) and (0,r+1) are taken. B(r+1) is left. This used only (T) and (C) for d.
* (b) By (a) it is not covered from below, and not by B(r+1) (rule 1). Y(1,r) is parallel to d. Y(1,r+1) would lie on B(r+1), so by M2 also on A(r+2), but (0,r+2) belongs to Y(0,r+1).
* (c) Look at (2,r+1) on floor v. It is not covered from below, nor by B(r+1) (rule 1), nor from above (rule 9 with (b)). If it is covered by Y(2,r+1), this lies on B(r+1), so it is of type O2, and (a) reflected gives A(r+2)_{v−1}, which is impossible as in (b). Y(2,r) is left.
* (d) (1,r) on floor v is not covered from below, by A(r), by Y(1,r) (rule 2) or by B(r) (part c). ∎

**Lemma 2.** If d = Y(x,r)_v, then (u,r) and (u,r+1) on floor v are not covered from below. (This is (C) one floor higher.)

*Proof.* By reflection let (u,r+1) on floor v be covered from below.
* **x = 1**, u = 0. *M1:* (0,r) on floor v−1 is not covered from above (rule 5), from below (C), or by Y(0,r−1) (parallel to Y(1,r−1)). Its neighbours (0,r+1) and (1,r) are taken. Contradiction. *M2:* A(r+1) is impossible, so A(r) and B(r+1) lie under d. Rule 3.
* **x = 0**, u = 1. Neither A(r+1) (its cell is taken) nor A(r) (rule 3) lies under d. So d is O1. (1,r) on floor v−1 is not covered from above (rule 5), from below (C), or by Y(1,r−1) (rule 2). So **B(r) lies under it.**
  * (1,r) on floor v: not from below, not B(r) (rule 1). Y(1,r−1) would lie on B(r), so by M2 on A(r−1), but (0,r−1) belongs to Y(0,r−1). So it is covered from above.
  * (2,r) on floor v: not from below, and not from above (rule 10). Y(2,r) or Y(2,r−1) would lie on B(r), so it is O2, and Lemma 1(a) reflected gives A(r+1) or A(r−1) on floor v−1. Both are impossible, because (1,r+1) is vertical there and (0,r−1) is taken. Contradiction. ∎

## 3. Proof of the Cone Lemma on floor w

P and Q are the cells under e on floor w−1. They are not covered from above, and not by one domino (rule 1). Not both are covered from below (rule 4). Nothing on floor 1 is covered from below. So if P or Q is, then w ≥ 3, and Lemmas 1 and 2 apply on floor w−1. For w = 2 the statement of Lemma 2 on floor w−1 is trivial. Cells that are blocked by a domino already named are not mentioned again.

### (T)

**e = Y(0,r)**, P = (0,r), Q = (0,r+1). Each is covered from below, by A, or by the y-domino leading away. A and A: rule 6. Up to reflection two cases must be excluded.
* *P from below, Q by A(r+1).* Look at (1,r) on floor w−1. From above: rule 3. From below: rule 8. Y(1,r−1): contradicts Lemma 2, since P is covered from below. So it is covered by B(r). By (T), under B(r) lies A(r), impossible since P is vertical on floor w−2, or Y(1,r), rule 7, or Y(1,r−1) with Y(2,r). So the last one holds. Under A(r+1) there must lie Y(1,r) (taken), or Y(1,r+1) with Y(0,r) (P is vertical), or B(r+1) ((2,r+1) is taken). Contradiction.
* *P from below, Q by d = Y(0,r+1).* Under d, Y(0,r) is impossible, so d lies on A(r+1), Y(0,r+2). By Lemma 1(b), (1,r+2) on floor w−1 is covered from above. By (d), (1,r+1) is covered from above, rule 12, or by Y(1,r). The latter lies on A(r+1), and next to it P is covered from below. This contradicts Lemma 2.

**e = Y(1,r)**, P = (1,r), Q = (1,r+1). A, A or B, B: rule 6. Up to reflection three cases must be excluded.
* *P from below, Q by A(r+1).* (0,r) on floor w−1: from above, rule 3. From below, rule 8. Y(0,r−1): Lemma 2.
* *P by A(r), Q by Y(1,r+1).* (0,r+1) on floor w−1: from above, rule 3. From below, Lemma 2. Y(0,r+1), rule 2.
* *P from below, Q by d = Y(1,r+1).* Under d, Y(1,r) is impossible, so by reflection A(r+1) and B(r+2) lie there. We show that (0,r+1) and (0,r+2) on floor w−1 are covered from above. Then rule 12 applies.
  * (0,r+1): not from below, and Y(0,r+1) is parallel to d. Y(0,r) lies on A(r+1), so Lemma 1(a) reflected gives B(r)_{w−2}, but P is vertical there.
  * (0,r+2): not from below (Lemma 2). Y(0,r+2) must lie on Y(0,r+1) or A(r+2), and both are blocked by A(r+1) and B(r+2).

**e = A(r)**, P = (0,r), Q = (1,r).
* Q by B(r): R2.
* One of P, Q from below, the other by a y-domino: Lemma 2.
* Two y-dominoes in the same direction: rule 2. In opposite directions: R1. ∎

### (F)

Let w ≥ 3, otherwise there is nothing to show.

**O1.** Let d = Y(0,r+1) and d′ = Y(0,r−1) on floor w−1. Suppose d is not full.
* *d lies on A(r+1).* Then (0,r) on floor w−2 is not covered by Y(0,r), so d′ lies on A(r). By Lemma 1(d) for d and for d′, (1,r+1) and (1,r) on floor w−1 are covered from above, rule 5, or by Y(1,r), which lies on two rungs, rule 6.
* *d lies on Y(0,r) and A(r+2).* By Lemma 1 reflected, B(r+1) lies on floor w−2, and (1,r+1) on floor w−1 is covered from above. (1,r) on floor w−1: from above, rule 5. From below, Lemma 2 for d′. Y(1,r−1), rule 2. So B(r). Under it must lie A(r), or Y(1,r), or Y(1,r−1) with Y(2,r). All are blocked by Y(0,r) and B(r+1).

The same holds for d′.

**O2.** Let A(r) and d = Y(0,r+1) lie under e. (1,r+1) on floor w−1 is not covered from above (rule 3).
* So d does not lie on A(r+1) (Lemma 1(d), Y(1,r) is blocked by A(r)), nor on A(r+2) (Lemma 1(b) reflected). Hence d is full, and Y(0,r) lies on floor w−2.
* (1,r+1) on floor w−1 is not covered from below (Lemma 2) nor by Y(1,r+1) (rule 2). So it is covered by **B(r+1)**.
* If A(r) is not full, B(r) lies under it. Then B(r+1) must lie on A(r+1), or Y(1,r), or Y(1,r+1) with Y(2,r). All are blocked by Y(0,r) and B(r). So A(r) is full.

**M1.** Let d = Y(1,r+1) and d′ = Y(1,r−1). Suppose d is not full. By reflection it lies on A(r+1) and B(r+2). By Lemma 2, (0,r) and (0,r+1) on floor w−1 are not covered from below, and Y(0,r−1), Y(0,r+1) are parallel to d′, d. Not both are covered from above (rule 5). So Y(0,r) lies there. It lies on A(r+1), so also on Y(0,r−1), and Lemma 1(a) reflected gives B(r)_{w−2}. So d′ lies on B(r), and by M2 on A(r−1). But (0,r−1) belongs to Y(0,r−1). The same holds for d′.

**M2.** Let B(r) and A(r+1) lie under e. (0,r) and (2,r+1) on floor w−1 are not covered from above (rule 3).
* *A(r+1) lies on Y(1,r) and Y(0,r+1).* Then B(r) lies on Y(1,r) and Y(2,r−1). (0,r) on floor w−1 is not covered by Y(0,r−1), because this would have to lie on Y(0,r) or A(r). So it is covered from below, and so is (2,r+1). Rule 11.
* *A(r+1) lies on B(r+1).* Then B(r) can only lie on A(r). So (0,r) is not covered from below, and Y(0,r−1) covers it. This lies on A(r), and Lemma 1(c) reflected excludes B(r) on floor w−1.
* So A(r+1) is full with Y(1,r+1), Y(0,r). Then B(r) can only lie on Y(1,r−1), Y(2,r), and is full.

**R1.** By reflection let d′ = Y(0,r−1) and d = Y(1,r) lie under e = A(r). By (T) for d′, (0,r) on floor w−2 is covered by Y(0,r) or A(r).
* *d lies on B(r) and A(r+1).* Both are blocked.
* *d lies on A(r) and B(r+1).* Then d′ lies on A(r). Lemma 1 reflected gives B(r−1) on floor w−2 and Y(2,r−1) on floor w−1. The latter lies on B(r−1), so also on Y(2,r). But (2,r+1) belongs to B(r+1).
* So d is full. Then neither A(r−1) nor A(r) lies on floor w−2, so d′ is full.

**R2.** Let B(r) lie under e = A(r). If B(r) is not full, it lies on A(r). So P is not covered from below, and by reflection d = Y(0,r) covers it. It lies on A(r), and Lemma 1(c) excludes B(r) on floor w−1. So B(r) is full. If P is covered by d = Y(0,r) and d is not full, it lies on A(r), which was just excluded, or on A(r+1), and Lemma 1(b) reflected says that (1,r) is covered from above. But B(r) covers it. ∎

### (C)

For w = 2 nothing lies below floor 1. Let w ≥ 3.
* O1, M1: Lemma 2 for the two y-dominoes under e.
* O2: (1,r) and (1,r+1) are covered by A(r) and B(r+1).
* M2, with B(r) and A(r+1): (2,r) and (0,r+1) are covered by rungs. By (F), Y(0,r) and Y(2,r) lie on floor w−2, so (0,r) and (2,r+1) are not vertical there. ∎

## 4. The bound

**Theorem 3.** Let b ≥ 2 and h = ⌊(b+3)/2⌋. Every tiling of every Q_n(V) over 3×b reaches one with no horizontal domino above floor h. So E(n) holds for all n ≥ h+1.

*Proof.* The component is finite. Take a tiling in it with least (Y, X). It is stuck. By (F), everything directly under a full domino on floor f ≥ 2 is full. So the y-dominoes under a full domino form complete pyramids down to floor 1. Count the rows they meet there.

| Domino on floor w | Rows on floor 1 | So |
|---|---|---|
| full y-domino Y(x,r) | r−w+1, …, r+w | 2w ≤ b |
| full rung in row r | r−w+1, …, r+w−1 | 2w−1 ≤ b |
| O2, on a full rung and a full y-domino | r−w+2, …, r+w | 2w−1 ≤ b |
| M2, on full rungs in rows r, r+1 | r−w+2, …, r+w−1 | 2w−2 ≤ b |
| R2, on a full rung in row r | r−w+2, …, r+w−2 | 2w−3 ≤ b |

A domino directly under e is full, and e is one of these. So w ≤ (b+3)/2. ∎

So a stuck tiling is a full pyramid below every domino, except that its **top** domino may sit on something narrower. The extra floor over 2×b is the straight pair of rungs R2 on top.

## 5. Checks, separate from the proof

The solver answers have no stored proofs. Logs are in [out/width3.txt](../code/width/out/width3.txt).
* *Rules* (`python width3_check.py rules`): each rule keeps the cells, needs the stated number of flips and trits inside these cells, and lowers (Y, X) on every floor.
* *Cone Lemma for all b and all floors at once* ([width3_windows.py](../code/width/width3_windows.py), written from the text of this note): 625 windows, no violation. Without any one of the twelve rules there is a violation.
* *Whole boxes* (`python width3_check.py lemma 6 6`): on 3×b×n for ten sizes from 3×2×5 to 3×10×7, no stuck tiling violates (T), (F), (C), Lemma 1, Lemma 2 or the bound.
* *The bound is attained* by stuck tilings for 4 ≤ b ≤ 10 (`python width3_check.py sharp 6`).
* *Random tilings* (`python width3_check.py walk 7 6 100 1`), lowered by the rules only, end below the bound.
