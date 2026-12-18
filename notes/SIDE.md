# The weaker hypothesis G is false

2026-12-18. This note refutes the sufficient hypothesis of [PATHS.md](PATHS.md#allowing-a-single-exterior-domino): *G(t,C,W) is connected for every t, C and every tiling W of the complement*. In the box 24×24×24 there are a layer t = 22, a set C and an exterior W for which G(t,C,W) has two classes that no edge joins. The proof is by hand from finitely many facts, and a standalone program checks those facts. The box theorem itself is not affected. No outside review.

Code and data are in `code/stairs/gtest/`. Run `python verify_g.py cert_t22.json` (standard library only, imports no project code).

## The reduction itself is sound

Before testing the hypothesis I re-derived the conditional reduction (G for all t, C, W implies the box theorem) as a fresh reader. The induction on t is correct.

* Deleting the recorded dominoes of a state of R, or of a record of R′ = R ∪ {r,y}, leaves exactly R(t−1,H), with H the unused part of L(t−1). The cell y is covered by the record, since its only neighbours in R′ are r and cells of C.
* The induction hypothesis is applied with a different exterior (recorded dominoes plus everything outside). This is legitimate because the hypothesis is stated for every exterior.
* The remark that consecutive links may need different lower completions is **not** a separate gap. The induction on t joins those completions.

So the box theorem follows from G alone. The difficulty is that G is false.

## Construction (t = 22)

Far-corner coordinates (i,j,k), level = i+j+k, box 24×24×24 (levels ≤ 22 lie entirely inside). Parameters a = 2, b = 1, w = a+b = 3, n = t−w = 19, h = n+1 = 20. In layer t = 22:

* **X**, two strips: 2 ≤ k ≤ h and (i < a or j < b). 57 cells.
* **E**, bottom rows: row k = 0 except the corner (22,0,0), and row k = 1 except i ∈ {0, 3, 21}. 41 cells.
* **Lo**, 34 *loose* cells of the enclosed triangle i ≥ a, j ≥ b, 2 ≤ k ≤ n, including the apex (a,b,n) = (2,1,19) and the gap end (19,1,2). The list is in `cert_t22.json`.
* C = X ∪ E ∪ Lo has the size required for R(t,C) to tile (34 is the value q of the strip formula in TWOSTRIPS.md).

All other cells of the layer are **missing**: the rest of the triangle, the top triangle k > h, and the four omitted cells of rows 0 and 1. The exterior W is any tiling of the complement in which every missing cell uses a side-safe partner (defined below). The certificate holds one such W with 5,834 dominoes. It also holds two tilings of R, one with the exit (0,20,2)–(0,20,1) on the left strip and one with the exit (20,0,2)–(20,0,1) on the right strip.

In level t−1 write Y for the strips (2 ≤ k ≤ h, i < a or j < b), O for row k = 1, Row0 for row k = 0, and **P = Y ∪ O ∪ Row0**. Let S2 be row k = 0 of level t−2.

**Side-safe partners.** A missing cell r with W(r) = y is *side-safe* if

* (i) the lower neighbours of y other than r avoid X ∪ E, or
* (ii) r lies in row 0 or row 1 (then every lower neighbour of r lies in P).

## Proof

Let Z be R, or R′ = R ∪ {r, W(r)} for a missing cell r. All three lemmas concern arbitrary tilings of Z.

**Lemma 1 (tight count).** In every tiling of Z the places P are covered exactly by the cells of X ∪ E paired downward, one cell of S2, and in case (ii) possibly r. No loose cell is paired into P. In case (i), and in case (ii) when y is paired with r or with an E cell, all of X is paired downward. In case (ii) with y paired to an X cell x, the cell x lies in row 2. Case (ii) with y paired to a loose cell has no tiling.

*Proof.* The lower neighbours of X lie in Y ∪ O and those of E in Row0 ∪ O. The t−1 = 21 cells of S2 have only t−2 = 20 neighbours below, in row 0 of level t−3, and all their other neighbours lie in Row0 ∪ O. So at least one of them is paired into P. |P| = 99 = |X| + |E| + 1.

* In case (i), y is not adjacent to X ∪ E. So X ∪ E pairs downward, these cells and one S2 cell need 99 places of P, and the count is exact.
* In case (ii), if y takes a cell x of X ∪ E, then r pairs downward into P. The users are again exactly |P| in number. Here x lies in row 2, since y lies in row ≤ 2.
* If y takes a loose cell, then r also needs a place in P, which would make 100 users for 99 places.

The count also excludes every other user of P. ∎

**Lemma 2 (landing).** In every tiling of Z exactly one cell of row h of X is paired into row n of Y. Its place, the *landing*, lies in the left half (i < a) or the right half of that row.

*Proof.* Row h of X has w = 3 cells. Their lower neighbours lie in rows h and n of Y. Row h of Y has w−1 = 2 places, and among the users allowed by Lemma 1 only row-h cells of X can reach it. By Lemma 1 it is fully covered, so exactly one row-h cell goes to row n (rows h and n are untouched even in case (ii)). ∎

Row n of X, apart from the apex, splits into a left half (i < a) and a right half (j < b). Each half sees only its own half of row n of Y and has as many cells as places (check 4). Below row n the two strips never share a place of Y ∪ O. So the half that receives the landing sends one domino down its own strip, and the exit lies on that strip. The proof only needs the landing.

**Lemma 3 (links keep the half).** If two tilings of Z differ by one flip or trit, their landings lie in the same half.

*Proof.* Suppose the move changes the partner of a row-h cell c. Its support is a unit square or a cube minus two opposite corners.

* **Support reaching level t+1.** Then it contains y, and its level-t cells are lower neighbours of y. In case (i) these are r and cells outside X ∪ E. In case (ii) they lie in rows ≤ 2 < h. Either way they do not include c.
* **Support with top level t and one level-t cell, namely c.** The new partner g of c is in P and was paired, inside the support, with a level t−2 cell. By Lemma 1 that cell is in S2, so k = 0. But g has k ≥ n−1 ≥ 4, so its level-t−2 neighbours have k ≥ 3. Contradiction.
* **Hexagon: three level-t cells around q.** The three cells are q−e₁, q−e₂, q−e₃, all paired with level t−1 cells of the support.
  * q ≠ y, because y would then have no partner.
  * q ≠ c+e₃, because its other two lower neighbours lie in the top triangle and at most one of them (r) is in Z.
  * So q = c+e₁ or c+e₂. The three cells are two adjacent cells of row h and one cell of row n. The three partners are one place of row h and two places of row n of Y. The landing moves between those two places.
  * Check 4 shows that these two places lie in different halves only for q = (a,b,h), whose third cell is the apex. The apex is loose, so by Lemma 1 it cannot be paired into P.

So the half never changes. ∎

**Theorem.** For the certificate (t = 22, C, W), the states of (t,C) with left landing and those with right landing are both nonempty, and no edge of G(t,C,W) joins them. In particular G(22,C,W) is disconnected in the 24×24×24 box. The same holds in every larger box obtained by adding regions that can be tiled, for example slabs of even thickness, since level 22 and its missing cells are unchanged.

*Proof.* The two tilings in the certificate have landings in opposite halves (check 6). The landing half is a function of the record, because the row-h cells belong to C.

* An ordinary link is a flip or trit in a tiling of R, and preserves the half by Lemma 3 with Z = R.
* An edge of G through a missing cell r is a path in the record graph of R ∪ {r, W(r)}. Each link of that path is a flip or trit in a tiling of that region, and W(r) is side-safe (check 5). So Lemma 3 applies to every step. ∎

## Checks

`python verify_g.py cert_t22.json` re-derives X, E, Y, O, Row0, S2 and the apex from the parameters ([log](../code/stairs/gtest/verify_g22.txt)). It checks:

1. W tiles the complement and the two given tilings tile R.
2. C = X ∪ E ∪ Lo with Lo inside the triangle, and the apex is loose.
3. Lemma 1: X → Y ∪ O, E → Row0 ∪ O, 21 cells of S2 with 20 below, |P| = 99 = 57 + 41 + 1.
4. Lemma 2 and 3:
   * row h has 3 cells and 2 places, and only row-h cells reach row h of Y;
   * the halves of row n are 2+1 and balanced;
   * the strips are disjoint below n;
   * the only hexagon whose two landing places lie in different halves has the apex as third cell.
5. All 144 missing cells use side-safe partners (140 by (i), 4 by (ii)).
6. The two tilings have landings in opposite halves, with exits on opposite strips.
7. **Lemma 3 by exhaustion.** Check 7 covers Z = R and Z = R ∪ {r, W(r)} for every missing r, 145 regions in all. In each it lists every flip and trit support through a row-h cell whose two matchings land in different halves. Each region has exactly one such support, the hexagon around (a,b,h) that contains the apex. In every case the rest of the region has no perfect matching, so the move never occurs. The half can only change through such a support, and whether it changes is determined by the support alone. So this verifies Lemma 3 for the certificate independently of the hand proof. The matching routine was also tested on positive cases: R itself, R minus dominoes of a tiling, and supports present in a tiling.

The whole run takes about 7 seconds. A second certificate at t = 23 (box 25×25×26, row-1 omissions 0, 11, 22, 41 loose cells) passes all seven checks (`cert_t23.json`, [log](../code/stairs/gtest/verify_g23.txt)).

Random walks of actual moves (`rwalk.py`) were tried first. Fewer than 2% of the applied moves touched row h, and the control with unsafe partners never changed the half either. They are **not** evidence and are superseded by check 7.

**The same criterion on the 744-cell example, by exact computation.** `gall.py` computes G for all exteriors at once on regions small enough to list every state.

* For every non-roof pair (r,y) it explores the whole record graph of R ∪ {r,y} with completions found by matching.
* Then, for each split of the components, it asks whether the complement minus the joining pairs still has a perfect matching.
* `test_small.py` compares states, components and excursion partitions with brute force (all tilings listed, moves found directly) in 2×2×2, 2×2×3, 2×3×3 and 2×2×4, in 244 cases, all agreeing.

On the t = 15 region of TWOSTRIPS.md (components 156, 1, 1 for exits 0, 1 and 13, 16³ box) the run in [logs_run15_orig_16.txt](../code/stairs/gtest/logs_run15_orig_16.txt) took 37 minutes. It examined 141 roof pairs and 73 non-roof pairs.

* All 9 side-safe non-roof pairs (cells of rows 0 and 1) leave the right component alone.
* Of the 64 unsafe pairs, 60 join all three components. These are the apex (2,1,12), the partners along both strips' inner edges that take an X cell, and the gap cells whose partner takes a row-1 cell of E. The other 4 are top-triangle pairs that join only the two left components.
* No split can be avoided by any exterior, so G(15,C,W) is connected for **every** W in that box. This confirms the earlier claim from STRIPS/ROWS by a different method.

In that region the apex has no side-safe partner, so every exterior bridges. The t = 22 construction makes the apex and one gap end loose and fills enough of the enclosed triangle to give every missing cell a side-safe partner.

**Why t = 22 is the smallest in this family.**

* Missing cells of the enclosed triangle need distinct side-safe partners, which are essentially the level-(t+1) cells with i ≥ a+1, j ≥ b+1, k ≥ 3. That is T(n−3) cells against T(n−1) cells in the triangle.
* So at least 2n−3 cells of the triangle must be loose, less one for an omission of row 1 that lies under the gap.
* The strip formula gives exactly q = 34 = 2·19 − 4 loose cells at t = 22 with a = 2, b = 1.
* `scan.py` found no instance for t ≤ 21, w ≤ 6, testing two choices of the middle omission per parameter set. A different family might be smaller.

## What this means

* **The obstruction.** It is the same as for the Layer Claim: a tight count on P plus a one-bit invariant, the landing half. An excursion can change the bit only if it gives the tight system one unit of slack. That means taking a cell of X or E while r is free to go below into S. Side-safe exteriors never do this.
* **The weaker induction (PATHS.md) cannot prove the box theorem.** Its hypothesis fails in a box.
* **The box itself is presumably still connected.** What the lemmas prove is this: every box tiling that agrees with W outside R ∪ {r, W(r)}, for a single missing r, has a landing half, and moves within such a region keep it. So any box walk between the two halves must at some point disturb the exterior by more than one domino at a missing cell. One natural way is to reroute W so that a missing cell next to X or E gets an unsafe partner. Whether such a walk exists here is untested.
* **Two possible repairs, both untested.**
  * **G₂ or G_k:** allow excursions that move k exterior dominoes. In this family a missing cell next to E always exists: the row-2 gap has n−1 cells but only n−2 places for loose cells. So a local reroute of W, probably with k = 2, may join the halves.
  * **Exterior allowed to change:** M ~ N if the extensions are joined for *some* exterior. The reduction then needs connectivity of the complement's tilings with R fixed. That is the same problem peeled from the near corner, so the induction becomes two-sided and has to be made well-founded.
* **Decisive next question.** Is there a family where no missing cell of the layer is next to X ∪ E at all, apart from rule-(ii) cells? Then every exterior would be side-safe, and no version that moves only partners of missing cells could work. That would retire the exterior-helper idea and point toward inductions in which C itself may change.
