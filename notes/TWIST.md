# The twist landscape and a funnel conjecture

2026-12-19. No outside review. Programs are in `code/twist/`; run them from that folder. The SAT scripts need `python-sat`. SAT results without certificates are evidence only.

## 1. Why every route so far failed

Three different methods failed for the same reason.

* **Peeling** (corner layers, the Layer Claim and the weaker hypothesis G; a face cut, the Crossing Lemma). Part of the tiling is held fixed. The fixed part creates a set of cells that exactly fills the room available to it, and then a single hidden bit (which strip gets the extra domino) cannot change. Proved in [PATHS.md](PATHS.md), [TWOSTRIPS.md](TWOSTRIPS.md) and [SIDE.md](SIDE.md).
* **Descent with a sum of local terms** (S = Σ|ψ|, windows). Patches with no legal move exist at every radius (compare the frozen windows of [WINDOWS.md](WINDOWS.md)), so no bounded window decides anything.
* In each counterexample the **whole box is still connected**. The walks that join the classes borrow room from outside the region that was held fixed.

So a proof has to (a) never hold part of the tiling fixed, and (b) use something global.

## 2. Two facts that limit any induction

* **Order ideals can be disconnected.** The 744-cell region of [TWOSTRIPS.md](TWOSTRIPS.md) is R(15,C) = (all cells of level < 15) ∪ C, with C in level 15. Every lower neighbour of a level-15 cell has level 14, so the region is closed downward in far-corner coordinates: it is a "3D Young diagram". Its tilings fall into three flip-and-trit classes (156, 1, 1; `code/stairs/verify15.py`). So no induction over all staircase regions can work. The class has to stay close to boxes. (Milet–Saldanha already note that some prisms over simply connected disks need refinement.)
* **Trits are essential and must sometimes go the "wrong way".** Flips alone fail inside one twist class (4×4×2, Saldanha 1912.12102, Fig. 5). Section 3 shows that a monotone climb in twist fails too.

## 3. A new idea, tested: the twist landscape

The twist (Milet–Saldanha) is an integer. Flips keep it, and every trit changes it by exactly ±1. No earlier route in this project used it. It is a global quantity, so the frozen-window obstruction does not apply to it.

Group the tilings into **flip components**. Each has one twist. An **up-trit** raises it and a **down-trit** lowers it. The sign of a trit depends only on its local shape (checked: 4 hexagon types × 2 configurations, independent of colour).

See [DUPLEX.md](DUPLEX.md) for the duplex certificate, exhaustive tests and their limits. `check_funnel.py` reproduces Milet's 4×4×4 count of 5,051,532,105 tilings by profile recursion. The isolated-tiling SAT counts agree with his 24 (6 at −4, 12 at 0, 6 at +4). All SAT results here are uncertified evidence.

**Climbing to the extreme twist is false.**
* At 2×3×4 the maximal twist has two flip components.
* At 4×5×6 there are flip-isolated local minima at twists −8, −7 and −6, while the minimum is at most −9.
* Also, the maximal twist of a box is not known (Milet's thesis gives only bounds).

**The funnel holds for two-floor boxes. It fails for general simply connected duplexes. The general box question remains open.**

> **Funnel Conjecture (F).** In every box, every flip component with positive twist contains a tiling with a down-trit, and (equivalently, by mirror symmetry) every flip component with negative twist contains a tiling with an up-trit.

| Test | Result |
|---|---|
| All tilings of 2×2×2, 2×2×4, 2×3×3, 2×3×4, 2×4×4, 3×3×4, 2×3×6, 2×4×5 | F holds for every flip component; twist 0 is a single flip component |
| 4×4×4, Milet's table plus SAT | the only flip-isolated local minima are at −4, the global minimum |
| SAT, flip-isolated, twist ≥ 1, no down-trit | none in 4×5×6, 4×6×6, 5×6×6, 6×6×6 |
| Two floors, every component on 3×3 to 3×11, 4×4 to 4×8, 5×5 and 5×6 | F passes. Multiple zero components occur, including nine on 4×8 |
| [All two-floor rectangles](FUNNEL.md) | **F proved by hand.** At positive twist either a down-trit is available or at most three flips add two verticals. No outside review |
| [Two-floor zero components](EXCURSION.md) | **Z+ and Z1 proved by hand.** A single excursion raises the best vertical count by at least two. No outside review |
| Hole-free polyomino bases | No failure through 17 cells. All shapes through 12, then all with a 3×3 square, necessary for nonzero twist |
| [153-cell base](../code/twist/duplex.txt), two floors | **F fails.** Twist +1, no flips, 28 trits all raising. Verified by `verify_duplex.py`. The vertical completion in 15×17×2 has 16 down-trits |
| Three floors, every component in 2×4×3, 3×4×3 and 4×4×3 | F passes. The last box has 10,885,344 tilings and 37 components, 17 at zero |
| 3×6×3, maximizing verticals alone | The strengthened statement fails. A twist +1 tiling with 16 verticals needs one flip to expose a down-trit. Run `python check_three_min.py` |
| [Three floors, candidate minima](FUNNEL.md), `python three_min.py a b` | F passes every admissible length in 3×4–3×60, 4×4–4×50, 5×6–5×20 and 6×6–6×10. All 12 positive candidates at 5×18 and 806 at 5×20 have exits after two flips. Finite checks only |
| SAT, flip-isolated local minima, any twist | 4×4×6: 2, all at −6. 4×5×6: 60, at −9 to −6. 4×6×6: 781 sampled, at −12 to −8. All negative. |

**SAT correction, 2026-12-19.** The previous combined twist and positive flip bounds reused sorting-network auxiliary variables in the flip counter. Withdraw the earlier conclusions for one and two flips. The zero-flip encoding did not use the counter. `sat_local.py` now reserves the auxiliary variables and supports partner indices above 255. With both bounds on 2×4×4 the corrected result agrees with brute force (26 positive tilings with ≤2 flips). A search cap on the flip component now gives an unknown result if no exit was found.

**New SAT evidence only, no certificates.** Forbid down-trits and seek twist ≥1. The bound counts flips at the seed only. In the table the direct runs use `python sat_local.py L M N -1 10 1 f`. The independent twist filter uses `python sat_local.py L M N -1 30000 post f` and computes twist in Python on the SAT seeds. Both use the same matching and move constraints. Dimensions below give the actual coordinate order. No positive seed appeared. Partial searches say nothing about unexamined seeds.

| Dimensions | Maximum flips f | Direct result | Seeds checked with Python twist filter |
|---|---:|---|---|
| 6×5×4 | 2 | — | 14,568, solver exhausted |
| 6×5×4 | 3 | — | 30,000, cap |
| 6×5×4 | 4 | timeout | ≥16,000, timeout |
| 6×6×4 | 1 | — | 12,001, solver exhausted |
| 6×6×4 | 2 | — | 30,000, cap |
| 6×6×4 | 3 | timeout | ≥19,000, timeout |
| 6×6×5 | 1 | — | 30,000, cap |
| 6×6×6 | 3 | timeout | ≥27,000, timeout |
| 8×6×4 | 0 | solver exhausted | — |
| 8×6×4 | 3 | timeout | ≥18,000, timeout |
| 8×6×6 | 0 | timeout | — |
| 8×6×6 | 3 | timeout | ≥13,000, timeout |
| 5×4×3, 6×4×3, 6×6×3 | 2 | — | 157, 276 and 6,482 respectively, solver exhausted |
| 8×6×3 | 2 | — | ≥16,000, timeout |

Direct runs were limited to 680 s (580 s for zero flips). Python-filter runs used 280 s, except 145 s for the four-flip and 6×6×4 three-flip samples and 95 s on three floors. Timeout counts are conservative, based on complete batches of 1,000.

**Two-floor SAT results, 2026-12-19. Uncertified evidence only.** Run `python sat_local.py a b 2 -1 10 1 f`. All intervals below include each integer. The table reports the solver status, separate from the hand proof. No positive seed was returned, so there was no seed component to explore.

| Base | Maximum seed flips f | Unsatisfiable | Unknown (timeout) |
|---|---:|---|---|
| a×a | 0 | a = 6–24 | — |
| a×(a+1) | 0 | a = 6–10, 12, 14, 16 | — |
| 15×17 | 0 | yes | — |
| a×a | 1 | a = 6–14 | a = 15–16 |
| a×a | 2 | a = 6–12 | a = 13–16 |
| a×a | 3 | a = 6–10 | a = 11–16 |

Initial limits were 65 s for squares with no flips, 55 s for the near-squares and 60 s with flips. Three timeouts were resolved on retry, with limits of 220 s at (24,24,0), 190 s at (12,12,2) and 180 s at (10,10,3). The 15×17 run had 90 s. Exploratory runs **without** the twist bound (`-1 50 none 0`, also uncertified) were satisfiable on squares 5–12 and unsatisfiable on 6×7. All sampled twists were negative.

**What F would give.** Every tiling reaches twist 0 with |twist| never increasing. The box theorem would then follow from

> **(Z)** all flip components of twist 0 lie in one flip-and-trit class,

for example in the strong form **(Z1)**, where each joins the component of the all-vertical tiling through tilings of twist −1, 0 or +1. For 4×4×4, `z1.py` checks explicit paths to the vertical tiling from all 12 isolated zero tilings and representatives of two disjoint 283,044-tiling components. The walks use four trits each and stay in [−1,1]. Milet's Table 4.1 supplies completeness of the component list.

**Assessment.** Milet's Lemma 3.13 cannot be strengthened to F on the same class of regions. Even in the rectangular completion every down-trit increases the absolute winding sum. For a rectangle one can maximize verticals and then take an outermost positive bend. Its fourth square corner always exists. If a pair of floor flips cannot expose a double, the bend either continues on the same diagonal or forces positive bends on both neighbouring diagonals. Finiteness rules out perpetual blocking. The three-floor height proof gives no automatic sign rule either. A checked trit lowers Φ from 5 to 4 and raises twist from +1 to +2. The sign at a minimum of Φ is still open.

**Second check of [FUNNEL.md](FUNNEL.md), 2026-12-19 (independent of the first, but not an outside review).** Sections 1–3 were re-derived step by step and no gap was found: the column determinant formula with parity, the trit change −4ε at p, q, r, s, the four cases at q, and the two nested maxima. `review_rect2.py a b` tests the conclusions as a black box with `landscape.py` only:
* 4Tw = Σ det(B,T);
* every vertical maximizer of a nonzero-twist component has the trit;
* at twist 0, both signs of trit;
* the three-flip claim.

All passed on every a×b×2 through 3×7 and 4×5. Only 3×7×2 is non-vacuous there: it has several components per twist level and one positive tiling without a down-trit.

**Two-floor connectivity was already known**, via Milet's sock area (Prop. 3.12), so F₂ is new but small. The same lemma gives vertical ascent in two floors: area-reducing moves are floor flips or trits, which never remove verticals. `va_test.py` confirms connected superlevel sets of the vertical count on all two-floor boxes through 3×7 and 4×5.

**Above two floors, verticals shifted by one floor are the obstacle.** Counting only verticals on floors 2k, 2k+1, the superlevel sets are connected on 2×2×4, 2×3×4, 3×3×4, 2×2×6 and 2×4×4. They fail on 2×3×6: two twist-0 components of 9 tilings each, whose middle floors are shifted verticals, are trapped at level 8. This is the same obstruction as the 3×6×3 example in [FUNNEL.md](FUNNEL.md) §6.

**The Z half, 2026-12-19.** [EXCURSION.md](EXCURSION.md) proves Z+ for every two-floor rectangle. Among maximizers of the number of verticals, minimize the sum of their row numbers. A corner trit at the first face of maximum positive height exposes a gain of two within three flips. Otherwise two adjacent jewels could move down by four flips in the original component. F at a maximizer of the new component supplies the return trit. The strict gain gives Z1, hence another proof of two-floor connectivity.

`python socks.py rect a b --z` checked all lengths through 3×11, 4×8 and 5×6. Nine bases have multiple zero components, all with least window one. All 38 smaller components pass Z+. The two seven-tiling components of 3×7×2 start with five verticals at best and reach seven by the return trit. The independent `z1_two.py` agreed on 3×5 and 3×7. `check_z_rect2.py` replayed the local moves through 3×7 and 4×5.

**Four floors.** If the minimum number of middle-gap verticals in a zero component is zero, apply F in the two slabs in pairs, then Z1 separately. In 4×4×4, eight isolated zero tilings each have four middle-gap verticals. Every neighbouring flip component has minimum four, yet a return trit reaches a component with minimum zero (`check_z_four.py`). This is why the final flips matter.

## 4. Smaller observations

* No tiling has at most one available move (flip or trit) in 4×4×4, 4×6×6 or 6×6×6, and none has at most two in 4×4×4 (`sat_degree.py`). So the smallest conceivable closed component, two tilings joined by their only move, does not occur there.
* No newer literature: a web search (December 2026) found nothing after the 2025 Klivans–Saldanha survey.

## 5. Open questions

1. **Four floors: reaching the middle cut.** Let D count the verticals crossing the middle gap of an a×b×4 box. Tilings with D = 0 split into two two-floor slabs. Those are connected, so the box is connected if and only if every tiling reaches D = 0 (the cut reduction of [PC4168.md](PC4168.md) for one plane). The extremal argument of [EXCURSION.md](EXCURSION.md) §2 uses no twist. No bounded number of trits always lowers the minimum of D over a flip component ([MIDDLECUT.md](MIDDLECUT.md)). That note states a one-trit descent conjecture for a combined objective, which passes every test so far. The first open box is 6×6×4.
2. **Three floors** (lower priority, since boxes with a side of three are already connected). At a positive bend the fourth site may use the other pair of floors. Control these cases after maximizing verticals, minimizing lower verticals and then minimizing x-dominoes, allowing setup flips before the down-trit. See the tests in [FUNNEL.md](FUNNEL.md).
