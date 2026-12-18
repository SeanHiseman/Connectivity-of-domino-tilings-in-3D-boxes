# Exchange Claim (X), case 2: one path (started 2026-12-16)

**The weaker hypothesis G below is FALSE (2026-12-18, later).** [SIDE.md](SIDE.md) gives t = 22, a set C and an exterior W in the 24×24×24 box with G(t,C,W) disconnected. Every missing cell there has a side-safe partner, so no excursion gives the tight system the slack needed to move the landing half. The proof is by hand, and `gtest/verify_g.py` checks every finite fact, including Lemma 3 by exhaustion. The conditional reduction itself was re-derived and is sound. Its hypothesis fails.

**Refuted on 2026-12-18, already for n = 2 in a free layer.** Two states at t = 24 differ on a single two-cell path and lie in different components even with hexagon turns allowed. This disproves (X) and the Layer Claim. The region has only part of layer 24. Connectivity of complete boxes remains open.

**Smaller example and family, 2026-12-18.** [TWOSTRIPS.md](TWOSTRIPS.md) gives a two-cell counterexample at t = 15 with 744 cells. Direct enumeration finds 158 states in components of sizes 156, 1 and 1. The two certified tilings differ on eight cells. Every common exterior permits a walk of at most 16 moves using a single exterior domino. Run `python verify15.py`. No minimality claim or outside review.

**Extension to a box, 2026-12-18.** The two saved tilings admit a common exterior in every even-volume box containing the region. For **every** such exterior, at most 456 moves suffice to join them. Only one exterior domino needs to move, and it returns to its original place. A particular exterior gives 444 moves. See [Extending the pair to complete boxes](#extending-the-pair-to-complete-boxes).

**All top matchings of this region.** The 3,983 states form exactly three components under ordinary links. Allowing one specified exterior domino to move joins these components in a graph of projected moves. The lower tilings witnessing consecutive links can differ. See [Allowing a single exterior domino](#allowing-a-single-exterior-domino) for the conditional induction and the distinction from an actual walk.

The count below proves separation for every state. Two explicit tilings certify that both sides occur. A separate Python program verified the certificates and the obstruction. No outside reviewer has checked the new result.

## Setting

Layer t-1 = L with the matroid M_(t-1). A state M matches C into L (c to some c-e_m); its **holes** H = L - M(C) form a basis. A single change moves c from d = M(c) to a hole g next
to c. It is allowed exactly when g lies in the circuit C(d;H) of d in H + d. Equivalently, g lies in every closed set spanned by holes that contains d.

Case 2 of Proposition 3: M1, M2 not joined, differing at as few cells as possible (n), along one path l0, c1, l1, ..., cn, ln. M1(ci) = l(i-1), M2(ci) = li, holes H0 + ln and H0 + l0, and
H0 + li is not a basis for 0 < i < n. So l1, ..., l(n-1) lie in the closed set cl(H0), and l0, ln do not. Every pair of states that differ at fewer than n cells is joined.
m_i is the third up-neighbor of ci (if it exists).

## Counterexample at t = 24

Use far-corner coordinates (i,j,k). For example all these layers fit without truncation in a 26 × 26 × 26 box. As in `STAIRS.md`, the region R(24,C) contains all cells of levels 0 through 23 and exactly C at level 24.

Take C to be the disjoint union of the following three sets in layer 24.

* X consists of the cells with 2 ≤ k ≤ 19 and min(i,j) < 3.
* E consists of (i,24−i,0) for 0 ≤ i ≤ 23 and (i,23−i,1) for 0 ≤ i ≤ 22 except i = 1,2.
* The last three cells are (17,3,4), (17,4,3), (18,3,3).

Here X names a set of cells, distinct from the claim (X). Write F for the cells with k ≥ 2 in L = layer 23, and O = L − F. An **exit** is a cell of X matched into O. The distinguishing edge joins p = (1,21,2) to b = (1,21,1).

### Exactly one exit in every state

1. Each of the 18 rows of X contains six cells, so |X| = 108. Every partner in F of a cell in X belongs to Y = {v in F with k ≤ 19 and min(i,j) < 3}. Indeed subtracting a unit vector never increases k or min(i,j). In layer 23 the rows k = 2 through 18 give six cells each, and k = 19 gives five. Thus |Y| = 107. At least one cell of X must exit.
2. There are 47 cells in O. The 45 cells of E can use only O. Also the 23 cells (i,22−i,0) in layer 22 have just 22 possible partners in layer 21, all with k = 0. All their other partners belong to O. Thus at least one cell of O must be a hole of the top matching, used by layer 22. This leaves at most one cell of O for X.

Consequently every state has exactly one exit, even if every cell is allowed to move. This is the mutual blocking sought in the path argument. A second exit would leave too little room for layer 22. Removing the only exit would force 108 cells into 107 places.

### Why the edge p–b cannot change

The only partner of p in O is b. A single change at p cannot change whether p exits, since every other cell keeps its partner. A change elsewhere leaves p alone.

For a hexagon turn involving p–b, the three cells of C would have to be q−e₁, q−e₂, q−e₃ for one q (see `STAIRS.md`, the split into (X) and (E)). Since b = p−e₃, we must have q = p+e₁ or p+e₂. Then q−e₃ would be (2,21,1) or (1,22,1). Both are absent from C. No hexagon turn can insert or remove p–b.

### Two states with different values of the invariant

The two tilings in [logs/pair24.json](../code/stairs/logs/pair24.json) each have 1,378 dominoes on the same 2,756 cells. Their matchings on C agree except at the two cells below.

| Cell | Partner in A | Partner in B |
|---|---|---|
| c₁ = (2,20,2) | a = (2,20,1) | d = (1,20,2) |
| c₂ = p = (1,21,2) | d = (1,20,2) | b = (1,21,1) |

Thus the path is a, c₁, d, c₂, b. In A the exit is c₁ and in B it is c₂. Both third neighbors are covered. In both states (2,19,2) is used by (2,19,3) and (0,21,2) by (0,22,2). The pair is shortest in the sense of Proposition 3 since states differing at just one cell are adjacent by definition.

The invariant separates A and B in (X). Every flip or trit projects to either an unchanged state or an adjacency, so it also separates their tilings in R(24,C). **This establishes disconnection without enumerating the components.** The proof relies on the absence of cells beyond the region. In a complete box a cell of C can also have a partner in layer 25.

### The full closed set and how to reproduce the construction

F has 253 cells. All its holes lie in the two triangles S = F − Y = {v in F with both i,j ≥ 3 or k ≥ 20}. Put

    H0 = S − {(17,3,3), (17,4,2), (18,3,2)}.

The common holes H0 number 143. The hole sets of A and B are H0 + b and H0 + a. The matroid rank on L is 144. The layer-22 count rules out every basis contained in F. In particular H0 + d fails. Since H0 is independent, F has rank 143. The verifier also checks H0 + x for every one of the 47 cells x in O by finding a matching. Thus cl(H0) = F, a full closed set in both states.

The construction leaves H0 in the two separated triangles and fills Y using X. Match X − {c₁,c₂} to Y − {d}. Match E to O − {a,b} by subtracting e₂, and the three remaining cells to S − H0 by subtracting e₃. Use the table for the last two choices. `counterexample24.py` finds the common matching and completes each tiling above it. The JSON certificate is a pair of lists of dominoes, each domino given by its two coordinate triples.

From this directory run `python verify24.py` with assertions enabled. Only that script and `logs/pair24.json` are needed. It imports no project code. It checks the formula for C, coverage, disjointness, unit edges, the two-cell difference and the capacity bounds. It also constructs fresh matchings for the two prescribed choices. As a separate check on actual moves, it lists every square and opposite-corner-deleted cube cycle through p–b in the region. There are two flips and two trits to consider. In each case the remaining region has a set with fewer neighbors than cells, verified directly after an unsuccessful augmenting-path search. Thus none of these four moves can occur. See `logs/pair24.txt` and `logs/verify24.txt`.

## Extending the pair to complete boxes

**Proposition.** Let A and B be the actual tilings in `logs/pair24.json`. In the coordinates above, the smallest box containing the region has sides 24, 25, 24. In this box, and in every larger box of even volume, there is a tiling W of the complement such that A ∪ W and B ∪ W are joined by 312 flips and 132 trits. The proof is computer-assisted. The walk is a certificate of existence. Its length is an upper bound.

The coordinate maxima in the region are 23, 24, 23. The smallest box therefore contains all of R, although it omits parts of the ambient layer 24 that are unused in R. The exterior in [logs/extension24.json](../code/stairs/logs/extension24.json) covers the remaining 11,644 cells with 5,822 dominoes. Either endpoint extended this way has 7,200 dominoes.

### The eight-cell cycle

The two full lists of dominoes in R differ on five alternating cycles of 8, 22, 30, 48 and 222 cells. The eight-cell cycle contains p–b. It can be switched with the help of the exterior domino from z = (2,21,1) to (2,21,2).

For a direct check, subtract (1,20,0) from the coordinates in this paragraph and write three digits for a cell. The four dominoes of A on this cycle are 010–011, 012–002, 100–000 and 102–101. The helper is 111–112. Each row below gives just the replacement dominoes.

| Step | Move | New dominoes |
|---|---|---|
| 1 | Flip | 102–112, 111–101 |
| 2 | Trit | 010–000, 100–101, 111–011 |
| 3 | Flip | 012–112, 102–002 |
| 4 | Flip | 012–011, 111–112 |

Step 2 leaves opposite corners 001 and 110 out of the unit cube. Step 4 inserts p–b and restores the helper. This identity only uses the ten displayed cells. It also works in any translated, reflected or rotated copy of the same pattern. A check inside a tiled 3×3×4 box is recorded in `logs/small24.txt`.

### Joining the actual tilings

The other four cycles require further moves. The walk in [logs/inside24.json](../code/stairs/logs/inside24.json) acts entirely within R with the eight cells removed. Its 309 flips and 131 trits change the restriction of A there to the restriction of B. It may move dominoes common to the two restrictions along the way. Concatenating the two walks gives the 444 moves claimed. The earlier invariant proves that using zero exterior dominoes is impossible.

For any target box with sides at least 24, 25, 24 and even volume, choose an axis whose final length is even. Enlarge that axis first. The new slab has an even transverse side because the initial box has two even sides. Pair cells along that transverse side. When enlarging either remaining axis, pair along the first axis, now even. The added slabs are disjoint and all their dominoes can stay fixed. This proves the assertion for all the stated sizes. See `logs/padding24.txt` for checks including the free-layer boxes 25×25×26 and 26×26×26.

### How much of the exterior matters

The shorter walks depend on two cells. Write h = (1,22,1), the other absent cell that prevented a hexagon. Both z and h lie in the complement, and every neighbor of either cell in layer 23 belongs to R. In a common exterior they must therefore be paired to z+eᵢ and h+eⱼ. Denote the direction pair by ij. The only collision is 21, where both partners would be (2,22,1).

| Directions ij | Moves for the eight-cell cycle | Conditions beyond the two directions |
|---|---:|---|
| 31, 32, 33 | 4 | None |
| 22, 23 | 6 | None |
| 11 | 8 | None |
| 12 | 10 | None |
| 13 | 6 | The extra domino (2,21,2)–(3,21,2) suffices |

For the first seven pairs, the walks are checked with all other exterior dominoes omitted. They therefore work for **every** common exterior of those types. For 13 with the indicated extra domino, flip it together with the domino at z, use the four-step walk, then undo the exterior flip. All eight types occur in the smallest box. The recorded W has five parallel dominoes and the verifier uses exterior flips on them to realize each type.

### Every common exterior

**Proposition (computer-assisted).** For any tiling W of the complement of R in a containing box, A ∪ W and B ∪ W are joined in at most 456 moves. Exactly one exterior domino suffices, and the earlier separation in R shows that at least one must move.

*Proof.* Use r = (3,19,2). It is absent from C. Its three neighbors of level 23 belong to R, so W pairs r with y = r+eᵢ for some i. All three choices fit even the smallest box. The three walks in [logs/repairs24.json](../code/stairs/logs/repairs24.json), in axis order, have the following verified lengths.

| Partner y | Moves to switch the eight cells | Total flips | Total trits | Total moves |
|---|---:|---:|---:|---:|
| (4,19,2) | 16 | 316 | 140 | 456 |
| (3,20,2) | 12 | 318 | 134 | 452 |
| (3,19,3) | 12 | 318 | 134 | 452 |

Start with A and just r–y. Each local walk ends with B on the eight cells, A on the rest of R and r–y restored. Now apply the 440 interior moves. The verifier checks the two endpoints with all other exterior cells absent. Thus putting back the rest of W leaves every step legal. This also settles direction pair 13 without the extra domino. The lengths are upper bounds. ∎

All three choices were also replayed in complete 24×25×24 boxes of type 13 with the extra parallel domino absent. Separate tests embedded the local supports in tiled 5×6×4, 4×4×3 and 3×4×4 boxes respectively. See `logs/small_repairs24.txt`. The proof uses the specific interior tilings A and B. It makes no assumption that different exterior tilings can be joined to each other.

### Checking the extension certificates

From this directory run `python verify24.py` and then `python verify_extension24.py` with assertions enabled. The latter uses only the Python standard library and the four JSON files `logs/pair24.json`, `logs/inside24.json`, `logs/extension24.json` and `logs/repairs24.json`. See [logs/verify_extension24.txt](../code/stairs/logs/verify_extension24.txt) for the replay.

Each step lists the new dominoes. The checker verifies that the cells are distinct, all dominoes are unit edges, the old partners stay within the step's support, and every partner there changes. It requires the support to be a unit square or a unit cube minus two opposite corners. In either case there are just two matchings on that support, so the step is a flip or trit. It checks exact equality with the target, including the entire exterior, for each representative. It also checks the interior walk separately.

`local24.py` constructs the exterior by matching after reserving the five dominoes and finds the short walks by breadth-first search. The search at r allowed interior dominoes within distance five of the cycle. `join24.py` searches from both tilings, favoring moves that reduce the number of disagreements. The verifier imports neither search program. No outside reviewer has checked this extension result.

## Allowing a single exterior domino

Work in a fixed box with layers Lₜ in far-corner coordinates. Take R = R(t,C) and a tiling W of its complement. The states and links of R are as in Theorem L. The following is a weaker sufficient hypothesis for the box theorem. **It is false: see [SIDE.md](SIDE.md).**

For each missing cell r in Lₜ − C, let y = W(r). Necessarily y is at level t+1 since R contains all lower layers. Form the region R′ = R ∪ {r,y}. Record the partners of **all** cells of C ∪ {r} in a tiling of R′. This record specifies the partner of y too, since y has only level-t neighbors in R′. As before, two records are linked when a single flip or trit in some tiling of R′ takes one to the other.

On the original states of R, keep the ordinary links. Also join M to N if, for some such r, their extensions by r–y lie in the same component of the record graph of R′. Thus a path can temporarily change the partner of y. Each new edge starts and ends with r–y in place. Call the resulting graph G(t,C,W).

**Conditional reduction.** If G(t,C,W) is connected for every t,C and every tiling W of the complement, then all tilings of the box are connected.

*Proof.* Induct on t to join any two tilings of R with the same exterior W by moves in the full box. For t = 0 there is at most one tiling. For a fixed state of R or a fixed record of R′, delete the recorded dominoes. The remaining region is R(t−1,H) where H is exactly the unused part of Lₜ₋₁. The recorded dominoes and the tiling outside the region in question give a common exterior for this smaller problem. By induction any two completions of the record are joined in the box, with that exterior restored at the end.

Hence one can reach a witness for the first link, make its move, then reach a witness for the next link, and so on. At the end of an excursion in R′, r–y has returned and W is restored. Connectivity of G now gives the induction step. Take R equal to the box to finish. ∎

This argument permits lower induction steps to move exterior dominoes of their own. A projected walk alone gives no bound on their number or on the number of actual moves.

**Testing every exterior by matching.** Split the ordinary components into two nonempty classes. Mark a possible exterior edge r–y if the record graph for R ∪ {r,y} joins extensions of some two states on opposite sides of this split. Delete all marked edges from the complement of R. A perfect matching of what remains is exactly an exterior W for which no edge of G crosses this split. Indeed each added edge across it would use one of the deleted dominoes, and each marked domino in W would supply such an edge. Thus G is connected for every W if and only if deletion destroys all perfect matchings for every split. This only reduces the search over W. Identifying enough marked edges is the hard part.

### The ordinary components at t = 24

**Proposition (computer-assisted).** For the C of the counterexample there are exactly three components under ordinary links, distinguished by the index i of the exit (i,22−i,2). The same components occur for (X).

| Exit i | Matchings within X including the exit | Choices in E | Choices on the last three cells | States |
|---|---:|---:|---:|---:|
| 1 | 18 | 21 | 7 | 2,646 |
| 2 | 1 | 1 | 7 | 7 |
| 20 | 1 | 1 | 7 | 7 |
| 21 | 18 | 1 | 7 | 126 |
| 22 | 171 | 1 | 7 | 1,197 |

The components are the first row, the second row and the last three rows together. Their sizes are 2,646, 7 and 1,330.

*Proof.* Write Oᵢ = (i,22−i,1). The k = 0 row of E has 24 cells and must fill the 24 places at k = 0 in L. Reading from i = 0 forces each partner. In the k = 1 row the cell at i = 0 must therefore take O₀. The others have indices 3 through 22 and may take Oᵢ₋₁ or Oᵢ. They leave O₁ and one Oⱼ with 2 ≤ j ≤ 22. For each j the matching is forced, taking Oᵢ₋₁ up to and including j and Oᵢ afterwards. The exit takes one of the two places. At i = 1 all j work, while at the other possible exits j = i. This gives the choices in E and excludes exit 0.

X uses every place in Y. Thus the three remaining cells Q = C − (X ∪ E) must use S = F − Y. In the order (17,3,4), (17,4,3), (18,3,3) they have 2, 3, 2 choices. The only shared choice is (17,3,3). Avoiding that place gives two assignments. Using it at exactly one cell gives 2 + 1 + 2. This accounts for the seven possibilities.

To count the matchings of X, start at k = 19. Its six cells must fill the five places of Y at that k. One cell sends its domino to k = 18. At every subsequent k down to 2 the row of Y has six places, one already taken from above. Thus each row of X sends exactly one domino to k−1. At k = 2 this is the exit.

For k ≤ 18 the row splits into two groups of three, one with i < 3 and the other with j < 3. Same-row edges stay within a group. Hence the group with an incoming domino must also send the outgoing one. Index this group by the small coordinate 0,1,2. If the incoming index is b and the outgoing index is a, the remaining two cells must match to their own index or the preceding one. This is possible exactly for a ≤ b and then forced. The other group is forced too. The row at k = 19 is a single chain with a unique matching after the outgoing cell is chosen.

Consequently the indices from k = 2 up to 19 form a nondecreasing sequence with first term min(i,22−i) and last term at most 2. This gives 1, 18 or 171 choices for first term 2, 1 or 0 respectively. The verifier also enumerates the X matchings directly and joins each list by hexagon turns. These turns preserve the occupied places in L, so any completion of one works for all in that list.

It remains to prove that the listed choices have completions and are linked within each claimed component. For each of the 25 pairs (i,j) the verifier holds an X matching fixed and checks six links spanning the seven choices on Q. At i = 1 it joins consecutive j by 20 links with Q fixed. Two further hexagon turns join exits 20 to 21 and 21 to 22, using a suitable matching of the remaining X cells each time. The 172 checks include a lower completion for every move. Thus all choices occur and the links suffice.

A single change cannot transfer the unique exit. A hexagon transferring it needs two cells of X at k = 2 with a common neighbor, so their indices differ by one. The only possible transfer between the displayed components would be between 1 and 2. It is excluded by the missing cell z as proved above. This argument excludes even the extra single changes allowed by (X). ∎

### Joining all three components for every W

**Proposition (computer-assisted).** G(24,C,W) is connected for this C and every common exterior W. In fact it suffices to use r = (3,19,2) throughout at this level.

*Proof.* The walks for A and B join the components of exits 2 and 1 for every partner y of r. For each such y, [logs/bridges24.json](../code/stairs/logs/bridges24.json) gives a path of records in R′ between exits 1 and 20. Both endpoints have r–y. The ordinary component count now gives the assertion. ∎

| y | Links witnessed by flips | Links witnessed by trits | Total links |
|---|---:|---:|---:|
| (4,19,2) | 5 | 36 | 41 |
| (3,20,2) | 8 | 66 | 74 |
| (3,19,3) | 4 | 66 | 70 |

Here is how the paths evade the count. Throughout the main part r takes (3,18,2) in S. In the first path y takes (4,19,1) from E, so there is room for **two** exits. The path opens exit 20, moves the free place through Y and closes exit 1. In the second and third paths y takes (2,20,2) or (2,19,3) from X. The remaining 107 cells of X can fill Y with **no** exit. From each end an alternating path leads to the same matching with no exit. The outgoing and returning parts restore r–y.

**Checks.** Run `python verify_bridges24.py` after the two earlier verifiers. `bridges24.py` generated the initial records and lists of changed partners. The verifier does not import the generator. It reconstructs each record, enumerates square and trit supports through a changed cell, checks the old and new dominoes and matches all remaining cells. Thus a witness exists for each link separately. See [logs/verify_bridges24.txt](../code/stairs/logs/verify_bridges24.txt). The checker also verifies the ordinary links and the strip enumeration used above.

As a second check on the three paths, a separate calculation listed squares and cubes at a changed cell, enumerated the two tilings on each candidate support and completed the remaining region with the matching routine from `local24.py`. All three paths passed. See [logs/crosscheck_bridges24.txt](../code/stairs/logs/crosscheck_bridges24.txt).

`python test_bridges.py` compares the main link test with direct enumeration in 2×2×2, 2×2×3 and 2×3×3 boxes, including regions enlarged by a domino. See [logs/test_bridges.txt](../code/stairs/logs/test_bridges.txt). No outside reviewer has checked these arguments.

## Earlier reductions, checked by a fresh Codex session on 2026-12-18

**Lemma P1 (split).** For 2 <= i <= n-1, m_i is not a hole of H0 with H0 - m_i + l0 + ln a basis.

*Proof.* Otherwise let S agree with M2 on c1..c(i-1), send ci to m_i, and agree with M1 on c(i+1)..cn. Its holes are H0 - m_i + l0 + ln, a basis. S differs from M1 at i < n cells and
from M2 at n-i+1 < n cells, so both are joined to S. []

**Lemma P2 (chord).** If m_i = l_j, then (i,j) = (1,n) or (n,0). In these two cases M1 or M2 is one single change away from a state that differs from the other by one cycle of n
cells (case 1 of Proposition 3).

*Proof.* If j > i, switch M1 along l0, c1, ..., l(i-1), ci, lj, c(j+1), ..., ln. The result has holes H0 + l0, differs from M1 at i + n - j < n cells, and from M2 by the cycle
ci, ..., cj (j - i + 1 cells, fewer than n unless i = 1, j = n). If j < i-1, take M1 on c1..cj, ci to lj, M2 on c(j+1)..c(i-1), M1 on c(i+1)..cn. It has holes H0 + ln, differs from
M1 at i - j < n cells (unless j = 0, i = n), and from M2 at n - i + j + 1 < n cells. []

For n = 3 the remaining cycle has 3 cells, so it is a hexagon turn and the pair is joined. For n >= 4 it is case 1 (cycles), which is open.

**Why it is hard (abstract example).** L = {l0, l1, l2, h}, holes two, the matroid with parallel classes {l0, l2} and {l1, h}. Cells c1 ~ {l0, l1, h}, c2 ~ {l1, l2}. The states
(c1,c2) -> (l0,l1), (l1,l2), (h,l2) exist; the first has no allowed change, so the claim fails for this matroid. Neither closed set alone traps the holes. Each one waits
for the other: {l1,h} needs c1 to come in before c2 leaves, {l0,l2} needs c2 to come in before c1 leaves. This matroid is transversal (one cell from each pair), so even the fact that
M_(t-1) comes from a matching problem does not exclude the example. At t = 24 the layers themselves allow mutual blocking.

## Independent audit, 2026-12-18

Theorem L holds, as does the equivalence of the Layer Claim with (X) and (E) together. Proposition 3 and P1/P2 give valid necessary conditions on a shortest counterexample. The matroid argument in `STAIRS.md` and Fact 1, Lemmas 1–2 and Theorem 2 in `COUNTING.md` also hold in the stated ranges. The abstract example has exactly the three states listed above. The fresh check found the following details to supply or clarify.

* In Theorem L the last cell of the box is u = far, which is x = 000. Empty families are pairwise connected vacuously. The split needs the six-cycle geometry now spelled out in `STAIRS.md`. A cycle with only two cells of C is impossible because two different cells have at most one common neighbor in the preceding layer.
* Existence of a basis is needed for both the contraction and the induced matroid in Fact 1. Cutting a tiling gives it. `STAIRS.md` includes the odd-volume version. The layer indices in the counting recursion must be large enough for the preceding layers to exist.
* P1 and P2 reduce other paths to shorter pairs or a cycle. Neither applies to the two-cell example. P1 has no internal index here. A chord in P2 would require two distinct common neighbors of c₁ and c₂.

`audit_layers.py` imports no earlier project code. It lists the tilings, finds square and cube moves directly and compares the projected graphs, including the fixed-matching fibers. It tests the component switches, path constructions, basis exchange and the abstract example. It also computes ranks from the bases for all subsets of the free layers through 4. The free tests through t = 4 and all nonzero layers of 2×3×3, 3×3×3 and 2×2×4 total 5,318 tileable regions and 502,741 tilings. The log counts 33,864 Fact 1 checks, 197,425 one-element checks of Lemma 1, 15 joint checks of Lemma 2 and Theorem 2, 16,545 P1 constructions and 14,218 P2 constructions. See `logs/audit_fast.txt`. These finite checks supplement the hand arguments.

## Searches before finding the counterexample, 2026-12-18

`path_attack.py` now appends both endpoint matchings to `logs/path_pairs_t_seed.jsonl` for every searched pair. It saves a status for unresolved pairs and the changed edges of each step for successful ones. The number of extra cells counts distinct cells of C moved outside the original difference. A hexagon counts as one step. These are lengths and counts for the routes found, with no assertion of minimality.

| Run | Generated states | Searched pairs | State where the 3,000 limit was reached | n | Moves on replay | Extra cells |
|---|---:|---:|---:|---:|---:|---:|
| `python path_attack.py 11 300 1` | 8,805 | 47 | 667 | 3 | 10 | 3 |
| `python path_attack.py 12 300 1` | 5,984 | 26 | 2,535 | 5 | 6 | 0 |
| Same t = 12 run | | | 4,150 | 2 | 7 | 2 |

`shape_checks.py replay` tries nearby helpers and then allows a full search up to 100,000 states. The saved routes settle every cap in these runs. The old t = 11 run saved no endpoints, so its identity with state 667 cannot be checked directly. See `logs/replay_11.txt`, `logs/replay_12.txt`, the `.retry` files and `logs/checked_routes.txt`.

`shape_checks.py` and `joint_checks.py` also tested cycles of at least four cells and disjoint paths that have to switch together. The free cases cover t = 8 through 12. The wall samples use 6×6×6 and 6×8×10 at t = 6, 8, 10, 12, 14. The table combines the new runs, including the replays counted once per original record.

| Sample | Single path, n ≥ 2 | Cycle | Joint paths | Single change |
|---|---:|---:|---:|---:|
| Free | 106 | 46 | 50 | 0 |
| Walls | 48 | 91 | 8 | 117 |

`python check_routes.py` independently checked all 466 records and 2,031 adjacency steps, including tileability of the holes and failure of each proper nonempty component switch in a joint pair. All these pairs joined. Of the 102 two-cell paths, 76 used three moves and no extra cell, 15 used three moves and one extra cell, 8 used four moves and one extra cell, 2 used five moves and one extra cell, and 1 used seven moves and two extra cells. These tests concern (X). A single change may still need several links in (E).

## Earlier computations

| What | Result | Script, log |
|---|---|---|
| All sets C, t = 3, 4: path pairs where every intermediate set fails | none: all 116,559 path pairs (t = 3: 522, t = 4: 116,037) have an intermediate state | `path_case.py t all`, `logs/path_4.txt` |
| 51,052 of the 292,400 sets C, t = 5 (stopped after 400 s) | 872 hard pairs, all n = 2, each settled by 3 single changes over m_1 or m_2 | `logs/path_5.txt` |
| Random C, t = 6 | 376 hard pairs: 286 settled by 3 single changes over m_1 or m_2, 55 by Lemma P1, 35 others joined in 2 to 5 steps | `logs/path_6.txt` |
| States built so that one to three closed sets are full, t = 6 to 12 | 379 hard pairs left after Lemmas P1, P2: 378 joined, in at most 7 steps; 1 undecided at t = 11 (the search stopped at its limit of 3000 states) | `path_attack.py`, `logs/path_attack_*.txt` |
| Traps: a closed set F, its covered cells B, cells meeting F only in B that cannot all fit, with two of them able to leave F | none in 522 closed sets, l = 5 to 12, about 45,000 choices of B | `swaptrap.py`, `logs/swaptrap_*.txt` |

For t <= 4 no hard pair exists, at t = 5 every hard pair found has n = 2 and a 3-step route, and the first harder ones appear at t = 6. So the tests at small t say little.
The earlier `path_attack.py` already allowed hexagon turns. It omitted the extra-cell counts. `path_case.py` found at most one extra cell in the 35 cases at t = 6.

## What did not work

A trap built from the rhombus {u1 <= 1, u2 <= 4} in layer 5 (`swap.py`): the rhombus is not closed. Its closure is the strip {u1 <= 1}, and that contains the exit of the second
cell. At t = 24 the triangle F is closed, and the two separated triangles can hold 143 independent holes. This is what lets X have more cells than available places in Y.

The probes in `boundary.py`, `forks.py` and `sectors.py` used hole bases and their full closed sets up to layer 12. A bound on all cells below a flat already fails at a corner with only one exit (`logs/boundary.txt`). A proposed rule for continuing toward holes in a coordinate sector fails at layer 11 (`step` in `logs/sectors.txt`). The search for two blocked exits in `logs/forks.txt` found none in its samples. The example above settles why this search cannot lead to a general exclusion.

Even in a full box, the dominoes meeting the bounding box of the eight-cell cycle need not suffice to switch it. Use the three-digit coordinates from the four-step walk. Cover the four other cells of the 2×2×3 block by the dominoes 001–(−1,0,1), 110–210, 111–121 and 112–212. Each outer tip has just one neighbor among the 16 covered cells. This forces all four dominoes there, leaving only the two matchings of the eight-cycle and no move between them. [logs/hull24.txt](../code/stairs/logs/hull24.txt) gives both tilings, a common completion in a 4×3×4 box and a six-step repair using one more domino. This rules out that restriction on the support.

## Next

The original Step 1c is stopped. [TWOSTRIPS.md](TWOSTRIPS.md) varies the two widths, length and location of the missing cells. It proves the weaker hypothesis for this family subject to a lower matching test. All 141 tileable regions checked through t = 29 passed. For every split, all three choices at one cell are marked. These are projected walks, and the lower induction steps for arbitrary regions remain open.

[ROWS.md](ROWS.md) proves the deletion property for this family through t = 80. The 105 matching certificates cover 14,535 choices of the original parameters. The new helper (a,b,n) also works when the omitted indices of E and positions of Q vary. It connects the projected records. Arbitrary lower completions still require the induction hypothesis.

Next prove the numbered row graph has a perfect matching and the two directed reachability properties for all admissible w ≤ n and m ≥ 3, or find where that test fails. A failed sufficient test would require a direct check of the physical matchings. Beyond the strips the aim is still to find exterior choices crossing each split of ordinary components, or an exterior that avoids them all.
