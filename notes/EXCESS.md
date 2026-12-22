# 4×6×N is connected for every even N

2026-12-21. Computer-assisted proof, no outside review. Run the programs from `code/excess/` with assertions enabled. They use only the standard library.

**Theorem.** For every k ≥ 1, all domino tilings of the 4×6×2k box are connected by flips and trits.

The 4×6×N boxes with N ≤ 6 were already covered, by a side of length at most 3, by the 4×5×N family, by the 4×4×N family, and by [BOX466](BOX466.md) for N = 6. The new cases are N = 8, 10, 12, …. Odd N ≥ 7 were open when this note was written and are now covered by [GOODHEIGHT](GOODHEIGHT.md).

The proof has two parts:
* **A reduction** (§1). Every box of even height reduces to a *window lemma* about four floors over its base, with holes in the top and bottom floors. If the lemma holds on every base, every even-volume box is connected.
* **Certificates** (§2–§4). The window lemma holds on the 4×6 base. The same method also certifies it on 2×3, 2×4, 2×5, 3×3, 4×4 and 4×5.

## 1. The reduction

Take an a×b×N box with N even, floors 0, …, N−1, paired as (0,1), (2,3), … as in [LOOPS](LOOPS.md).
* A vertical domino between floors g−1 and g, for even g, is a **crossing** at gap g. Let D_g be the number of crossings at gap g, and put D_0 = D_N = 0.
* A vertical domino inside a pair is a **jewel**.
* A tiling with every D_g = 0 is a stack of two-floor tilings. Two-floor boxes are connected (Milet–Saldanha; also [EXCURSION](EXCURSION.md) with [FUNNEL](FUNNEL.md)), so all such stacks form one class.

**The window at gap g.** Take floors g−2, …, g+1 and hold every other domino fixed.
* Cells of floor g−2 covered from floor g−3 are **holes** H₀. These are the crossings at gap g−2, so |H₀| = D_{g−2}.
* Cells of floor g+1 covered from floor g+2 are holes H₃, with |H₃| = D_{g+2}.
* The window's middle crossings number D = D_g.

The **excess** of the window is e_g = 2D_g − D_{g−2} − D_{g+2}.

**Lemma 1.** If some D_g > 0, then some gap g has D_g > 0 and e_g > 0.

*Proof.* Take a maximal run g₁ < … < g₂ of consecutive even gaps with D_g > 0. Then D_{g₁−2} = D_{g₂+2} = 0, and the sum of e_g over the run telescopes to D_{g₁} + D_{g₂} > 0. ∎

**The window lemma LLW(a×b).** Consider floors 0–3 over an a×b base, with any holes H₀ in floor 0 and H₃ in floor 3. If a tiling of this region has 2D > |H₀| + |H₃|, then flips and trits inside the region reach a tiling with smaller D.

**Theorem 2.** If LLW(a×b) holds, then a×b×N is connected for every even N. If LLW holds on every base, every even-volume box is connected.

*Proof.*
1. Start from a tiling with some D_g > 0. By Lemma 1, choose g with e_g > 0. Its window satisfies the hypothesis of LLW.
2. The window moves change only dominoes inside floors g−2, …, g+1. So D_g falls and every other D_h is unchanged.
3. The total number of crossings therefore falls. Repeating this reaches a stack, and all stacks are connected.

For the second statement, stand the box on an even side. ∎

## 2. Certifying the window lemma on one base

Let O count the jewels of the window and R the sum of their y coordinates. Order Φ = (D, −O, R) lexicographically. It suffices to show:

> every window tiling with e = 2D − |H₀| − |H₃| > 0 has flips and trits inside the window that lower Φ.

While D is unchanged, e stays positive, and Φ takes finitely many values, so D must eventually fall.

A tiling contradicting this would satisfy the following formula. Its variables are:
* a domino indicator for each pair of adjacent cells;
* a hole bit for each cell of floors 0 and 3;
* a reach bit for each base site;
* counter bits.

The clauses:

* **Cover and overlap.** Every cell is covered by exactly one domino, or by its hole bit on floors 0 and 3.
* **Excess.** e > 0, by Lemma 3 and a counter.
* **No alternating cancellation**, by Lemma 4 and the reach bits.
* **Supports.** Every image of every excluded support, as in [BOX466](BOX466.md) §2: a set of dominoes with a sequence of flips and trits inside its own cells that lowers Φ. Φ is a sum over dominoes, so such a sequence lowers Φ in any tiling containing the set.

**Lemma 3 (colour count).** Colour base sites by x + y. For either colour c,

  2D_c − |H₀,c| − |H₃,c| = e/2,

where D_c counts the crossings at sites of colour c, and H_{z,c} the holes at sites of colour c.

*Proof.* Let s_c be the number of sites of colour c, J_c the number of lower-pair jewels at them, and X_z the number of horizontal dominoes on floor z. Each horizontal domino covers exactly one cell of each colour.
* On floor 0, the s_c cells are holes, jewel bottoms, or cells of floor-0 horizontals: s_c = |H₀,c| + J_c + X₀.
* On floor 1, they are crossings, jewel tops, or cells of floor-1 horizontals: s_c = D_c + J_c + X₁.

So D_c − |H₀,c| = X₀ − X₁, which does not depend on c. The upper pair gives D_c − |H₃,c| = X₃ − X₂ in the same way. Adding, 2D_c − |H₀,c| − |H₃,c| is the same for both colours. The two values sum to e, so each is e/2. ∎

**Encoding the excess.** For a colour with s sites, list 4s literals: at each site, the negated crossing twice and the two hole bits. By Lemma 3 exactly 2s − e/2 of them are true, so e > 0 means fewer than 2s.
* A counter bit labelled (S, i) is meant to be true exactly when at least i occurrences in the sub-list S are true.
* Each counter clause derives a bit from bits on smaller sub-lists.
* Two unit clauses forbid 2s true occurrences, one for each colour.
* Under these meanings every counter clause holds at every window with e > 0.

**Lemma 4 (alternating cancellation with holes).**
* *Availability.* A base edge is **available** when floor 1 carries the horizontal domino on it, or both ends carry jewels of the lower pair, and the same holds for floor 2 with the upper pair. A hole at a site rules out a jewel there in that pair.
* *Claim.* Suppose a base walk starts at a black crossing, ends at a white crossing, and every even-numbered step is available. Then flips alone lower D by 2.

*Proof.* The proof of [BOX466](BOX466.md) Lemma 1 applies verbatim.
* Each jewel flip uses two cells covered by jewels, never a hole.
* Every cell touched is covered by a window domino before the first move.

The reach clauses say:
* black crossings are reached;
* a reached black site reaches its white neighbours;
* a reached white site reaches a black neighbour across an available edge;
* no white crossing is reached.

If no such walk exists, setting the bits to the actually reachable set satisfies them. ∎

## 3. The certificates

Each file `code/excess/win_out/AxB.rup.gz` begins with one JSON array: the base dimensions, the counter labels (each a sub-list and its bits by rank), and the initial clauses. Every later line is a derived clause, then 0, then the numbers of earlier clauses that justify it by unit propagation. The last derived clause is empty.

| Base | Cover + overlap | Reach | Counter | Supports | Initial clauses | Derived clauses | Deepest support search |
|---|---:|---:|---:|---:|---:|---:|---:|
| 2×3 | 200 | 41 | 222 | 141 | 604 | 91 | 3 |
| 2×4 | 288 | 58 | 370 | 270 | 986 | 255 | 4 |
| 2×5 | 376 | 75 | 558 | 391 | 1,400 | 492 | 4 |
| 3×3 | 352 | 69 | 464 | 380 | 1,265 | 390 | 4 |
| 4×4 | 720 | 136 | 1,314 | 3,916 | 6,086 | 28,569 | 7 |
| 4×5 | 936 | 175 | 1,994 | 9,305 | 12,410 | 132,628 | 7 |
| 4×6 | 1,152 | 214 | 2,802 | 16,758 | 20,926 | 588,479 | 11 |

The supports were found by a SAT-guided search, and the proofs were produced by a SAT solver and trimmed. Neither the search nor the solver is trusted.

## 4. Checks

Two separately written checkers read only the certificate files. Each justifies every initial clause by its meaning:
* cover and overlap from the grid, with hole bits;
* reachability by Lemma 4;
* counter clauses by the meaning of their bits;
* each support clause by a **fresh breadth-first search** over flips and trits inside that support's own cells, lowering Φ. No stored move sequence is used.

Each then checks every hinted derivation down to the empty clause.

| Program | Command | Time for all seven |
|---|---|---:|
| `win_check.py` | `python -I -S -B win_check.py 2x3 2x4 2x5 3x3 4x4 4x5 4x6` | 28 s |
| `win_check3.py` | `python -B win_check3.py 2x3 2x4 2x5 3x3 4x4 4x5 4x6` | 48 s |

`win_check3.py` accepts a counter clause only under one of two sound lower bounds for the derived count:
* the premises occupy disjoint occurrences of the sub-list;
* fixed literals are counted first, and the remaining premises share no variable.

Both checkers pass on all seven bases.

What is trusted: the Python runtime, Lemmas 1, 3 and 4, and the connectivity of two-floor boxes.

**What the other bases give.**
* 4×4 and 4×5 reprove 4×4×2k and 4×5×2k by a different method.
* The bases with a side of length 2 or 3 give boxes already covered by [HEIGHT3](HEIGHT3.md).
