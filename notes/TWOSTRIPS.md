# Two strips and one exterior domino

**Update, 2026-12-18.** [ROWS.md](ROWS.md) checks the deletion condition for the full family through t = 80 and allows more choices of E and Q. It gives two obstructions for arbitrary t and a sufficient graph test depending only on t and w. The proof for unbounded t remains open.

2026-12-18. This is a family of counterexamples to the original Layer Claim and a sufficient matching test for the weaker induction in [PATHS.md](PATHS.md#allowing-a-single-exterior-domino). The test works on the 141 tileable regions in the search below. The smaller example at level 15 also has actual walks joining two specified tilings for every common exterior. No outside review yet.

## A 744-cell example

Take all cells of levels 0 through 14 in far-corner coordinates and the following cells at level 15.

* At k = 0 take i = 0 through 14. At k = 1 take i = 2 through 13.
* At 2 ≤ k ≤ 13 take all cells with i < 2 or j = 0.
* Add (12,1,2).

The two tilings in [logs/pair15.json](../code/stairs/logs/pair15.json) have 372 dominoes each and differ on just eight cells. Their top matchings differ as follows.

| Cell | First partner | Second partner |
|---|---|---|
| (1,12,2) | (1,12,1) | (0,12,2) |
| (0,13,2) | (0,12,2) | (0,13,1) |

The two strips have 36 cells and only 35 possible places at k ≥ 2. The other two rows of the top matching use 27 of the 29 places at k < 2. Another place is required by the row of 14 cells at level 13, k = 0, which sees only 13 neighbors at level 12. So exactly one strip cell exits to k = 1. The exit cannot move between the two displayed cells. A single change cannot transfer it, and a hexagon transferring it would need (1,13,1), which is missing. This is a two-cell failure of (X). No minimality in t is claimed.

`python verify15.py` uses no formula for the number of states. It branches on unused top partners, pruning by matching the remaining cells. It finds 158 states. Both ordinary links and (X) have component sizes 156, 1 and 1. The checker joins states by actual links and checks that no extra adjacency crosses the resulting components.

For any common exterior the missing cell (2,11,2) has three possible partners. Translate each move of [logs/repairs24.json](../code/stairs/logs/repairs24.json) by (−1,−8,0). The checker replays the appropriate walk with **only** that one exterior domino present. The three lengths are 16, 12 and 12 moves, respectively. No further moves are needed. The checker also tiles the remaining exterior for each choice in the 16×16×16 box. See [logs/verify15.txt](../code/stairs/logs/verify15.txt).

## The family

Use a box with uncut layers through t. Let a ≥ 2, b ≥ 1, 0 ≤ p ≤ a−2. Put

    w = a+b,   n = t−w,   h = n+1,
    q = floor((t+1)²/4) − wn − 2t + 3.

Assume h ≥ 5 and 0 ≤ q ≤ n−3. In layer t take C = X ∪ E ∪ Q as follows.

* X consists of the two strips 2 ≤ k ≤ h with i < a or j < b.
* E contains the k = 0 and k = 1 rows with j > 0, except for the two cells of the second row at i = p,p+1.
* Q consists of (t−2−b−d,b+d,2) for 0 ≤ d < q. It extends the right strip along row 2.

The three sets are disjoint. Their combined size is the required top matching size. The smaller example has (t,a,b,p) = (15,2,1,0). The earlier level-24 example uses a different Q.

Write L for layer t−1, Y for the two strips defined as for X but in L, S for the rest of L at k ≥ 2, and Oᵢ = (i,t−2−i,1). Let H be S with the places x−e₁ for x in Q removed. Define B to be H together with all levels through t−2, **omitting** the k = 0 rows of levels t−2 and t−3.

### The ordinary components

**Proposition.** The region R(t,C) has a tiling if and only if B has one. When it does, the ordinary links and the adjacency of (X) each give exactly three components. The index of the exit lies in one of the following three sets.

| Exit indices | Number of states |
|---|---:|
| {p} | (t−2−p) binom(n+a−2−p, a−1−p) |
| p+1 through a−1 | binom(n+a−2−p, a−2−p) |
| t−b−1 through t−2 | binom(n+b−1, b−1) |

*Proof.* The n rows of X have w cells each. Y has w in each row except for w−1 at k = h. Every place for X outside Y is an Oᵢ, reached by a cell at k = 2. The k = 0 row of E is forced to fill all t places at k = 0 in L, starting at i = 0. The k = 1 row uses t−3 of the t−1 places Oᵢ. At least one Oᵢ must be left for the lower region, since the t−1 cells at k = 0 in level t−2 have just t−2 possible partners at level t−3.

Thus X fills Y and has exactly one exit. Q cannot use Y or an Oᵢ. In increasing order of d each cell of Q is forced to subtract e₁, since the other same-row choice is in Y or was just taken. The one remaining Oᵢ must pair to the cell immediately below it in the k direction at level t−2. The rest of the two omitted rows form two paths with forced matchings, leaving precisely B. These statements also construct the lower completion for any choice of the remaining Oᵢ if B tiles.

In the k = 1 row of E the cells with i < p are forced to take Oᵢ. The rest leave Oₚ and one Oⱼ, with p+1 ≤ j ≤ t−2. For each j the assignment is unique. The cells at p+2 through j take Oᵢ₋₁, and the later ones take Oᵢ. At exit p all these j work. For any other exit j is its index.

For each row of X exactly one domino goes to the next smaller k. This follows by counting downwards from row h. For k < h same-row edges stay on their own side, so the incoming and outgoing dominoes use the same side. On that side, index the cells by i on the left or j on the right. If the incoming place has index d and the outgoing cell has index c, the remaining matching is unique for c ≤ d and impossible for c > d. Indeed each remaining cell sees only its own index and its predecessor, with the two ends forcing the choices. The top row h is a single chain, uniquely filled after its outgoing cell is chosen.

The outgoing indices from row 2 to row h are therefore a nondecreasing sequence in 0 through a−1 or 0 through b−1. For first index c on a side of width m there are binom(n+m−2−c,m−1−c) sequences. Summing and including the choices for E gives the table.

At fixed exit, decreasing any allowed entry above row 2 by one changes two cells of that row and one in the preceding row. The two assignments on those three cells form an alternating hexagon, hence a trit. This connects all sequences to the constant one. At exit p, moving j to j+1 changes one cell of E and shifts the free O by one. The two O cells, their two neighbors at k = 0 in level t−2, the common neighbor of those two in level t−3 and the changing cell of E form the trit. The two k = 0 rows outside this support have identical forced matchings.

For consecutive exits i,i+1 in the same interval of the table, use the larger of their two small-coordinate indices in all rows above 2. Turn the hexagon on those two exit cells and the cell of E at k = 1, index i+1. It uses Oᵢ, Oᵢ₊₁ and (i,t−3−i,2). This connects each displayed interval. A single change cannot transfer an exit. A hexagon can only transfer it between consecutive indices, and the one between p and p+1 would require the missing cell of E at p+1. This proves separation even for (X). ∎

## A sufficient test using one lower matching

Set r = (a,t−a−2,2), s = r−e₂. Then r is missing from C and s belongs to H by the bound on q. Let D be the nonnegative cells

    x−eᵢ−eⱼ,    x in X ∪ {r},    1 ≤ i < j ≤ 3,

with k < h. All lie at level t−2 with k ≥ 1.

**Proposition.** Suppose B tiles and B − {s,f} tiles for every f in D. For every tiling W of the complement, the graph G(t,C,W) of [PATHS.md](PATHS.md#allowing-a-single-exterior-domino) is connected. It suffices to use r as the missing cell throughout this level.

The second condition can be checked by one search. Start with a matching of B, remove s and expose its partner. From an exposed cell u follow an edge to v ≠ s and then the original matching edge from v. The reached cells are exactly the possible exposed cells. A simple search path moves the unmatched cell by reversing alternate edges. Conversely, the symmetric difference with a matching leaving f exposed supplies such a path. The initial matching also works for a zero-length path.

### Proof of the proposition

Let y = W(r), necessarily r+eᵢ for one of the three axes. We join exit p to each of g = p+1 and g = t−b−1. Set the unused indices of E to p and g. The following paths are paths of records on C ∪ {r}, with y paired to one recorded cell. They are generated in `strip_paths.py`.

Here is the rule for checking a move. If one recorded cell x changes between x−eᵢ and x−eⱼ, the fourth cell of its square is f = x−eᵢ−eⱼ. On the paths below, once the two level-(t−1) places of this square are used, exactly one O remains for the forced two rows. The rest to tile is B − {s,f}. In particular both endpoints can use the same lower completion off the square. When y trades partners, the move is either a square entirely in the recorded levels, leaving B, or a trit using s and a fourth lower place f, leaving B − {s,f}. We specify these trades below. The proof only needs a completion separately for each move.

**First construction.** Use this for y = r+e₁ and also for y = r+e₂ when g = p+1. Put u = y−e₃ in E. If u has Oₐ, flip the two dominoes at y and u so y takes u and r takes Oₐ. Then change r to s. Otherwise u has Oₐ₊₁. In this case y = r+e₁. A trit takes r–y, u–Oₐ₊₁ and s–f to u–y, r–s and Oₐ₊₁–f, with f = r−e₂−e₃. In either case there is now room for two exits.

Start with exit p and use outgoing index a−1 in every higher row. For the target use exit g with the same higher rows when g = p+1, or with constant right index b−1 for the distant exit. Move the cell at g to the O with index g, then move each cell whose target is the just freed place, ending at the old exit p. For the consecutive exits this takes two changes. For the distant exit the changes go up the right strip along j = b−1, down the left strip along i = a−1 and then along row 2 to p. At row h each affected cell changes between a vertical and a same-row edge, so the square's fourth cell always has k < h. The two exits coexist while the vacancy passes through Y. Undo the trade with y, now leaving Oₚ for the lower rows.

**Second construction.** Use this for y = r+e₂ when g is distant, and for y = r+e₃ in either case. Write u = y−e₁ = (a−1,t−a+1−k₀,k₀), with k₀ = 2 or 3 respectively. With y taking u, the remaining X cells can fill Y with no exit. Use this matching Z as the common middle record, with r taking s.

* On the right subtract e₁.
* On the left subtract e₂ except at i = a−1 above row k₀, where one subtracts e₃.

To reach this record from either exit d in {p,g}, first specify the original partner v of u. Normally v = u−e₂. When d = a−1 use v = u−e₃ instead. This exception occurs only for k₀ = 3. Starting at place v, take its owner under Z, specify that cell's original partner as follows, and continue from that place until reaching the exit cell.

* For a distant right exit, the owners go up the left edge i = a−1, subtracting e₂, then down the right edge j = b−1, subtracting e₃.
* For a left exit d < a−1, go along row k₀+1, subtracting e₁ down to index d, then subtract e₃ to descend to row 2.
* In the exception there is just the exit cell at row 2, index a−1.

The last original partner is O with index d. These lists follow directly from the displayed Z, visit distinct cells and define an original matching together with u–v and Z elsewhere. If v = r−e₁, flip to y–u and r–v, then change r to s. Otherwise k₀ = 3 and v = u−e₂. Trade r–y, u–v, s–f for u–y, r–s, v–f by a trit with f = r−e₁−e₂. Now v is free. Move the listed owners in order to their places in Z, ending with no exit. Throughout, one of Oₚ and the O at g remains available for the two forced rows off the current move. The only same-row changes between two lateral edges occur at k₀+1 ≤ 4 < h. Thus all required fourth cells are in D. The two paths reach the same record, so following one in reverse finishes the connection. ∎

Every split of the three components separates p from at least one of the two other representatives. Deleting the marked exterior edges for that split isolates r. No exterior matching can avoid them.

## Computations and limits

From `code/stairs` run `python verify_strips.py` with assertions enabled. It takes 12 ≤ t ≤ 29, 3 ≤ w ≤ floor(t/2), the stated bounds on q, and all the indicated widths and p. The script checks the lower matching, the deletion test and every projected move by its actual square or trit support and remaining cells. It also tests all three exterior partners in a box with its first two sides t+1 and its third side the least even integer ≥ t+1.

* [logs/strips.txt](../code/stairs/logs/strips.txt) gives the component sizes and six route lengths for every successful case. Six width triples have no lower tiling. Both matching routines reject them.
* [logs/strip_exteriors.txt](../code/stairs/logs/strip_exteriors.txt) records 141 tileable regions, 423 exterior choices, 846 projected walks and 21,864 projected links. The exterior tests use the same alternating-path search on the complement.
* [logs/strip_small.txt](../code/stairs/logs/strip_small.txt) compares the deletion test to separate matching searches on small boxes and cuts of tiled boxes up to level 12.

An earlier choice of Q failed at t = 27, w = 7. Placing its five cells at k = 22, i = 0 through 4 forces them to use all five places at k = 22 in S. The lower region then fails the matching test for the four tested width pairs. See [logs/strips_cap.txt](../code/stairs/logs/strips_cap.txt). Placing Q at k = 2 as defined above allows tileable cases at t = 27.

The 141 results concern the graph of records. Joining arbitrary lower completions still needs the induction hypothesis. For the stronger results and the remaining question for unbounded t see [ROWS.md](ROWS.md). The full-box theorem is proved in [EVERYBOX](EVERYBOX.md).
