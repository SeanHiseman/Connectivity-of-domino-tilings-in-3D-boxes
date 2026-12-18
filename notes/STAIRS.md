# Peeling a box from one corner, one cell at a time (2026-12-16)

Goal: all domino tilings of a box of even volume are connected by flips and trits.  This route treats all bases and all heights at once.
**2026-12-18. Both the Link Claim and the Layer Claim are false.** Theorem L remains a correct conditional reduction. A two-cell path in free layer 24 refutes (X) and the Layer Claim. See [PATHS.md](PATHS.md) for the proof, the tilings and the independent checker. The complete-box theorem remains open.
2026-12-18: a fresh Codex session checked Theorem L, the split, Proposition 3 and the matroid argument. No outside review. This check did not cover the earlier sealed-pair lemmas.

## Setting

Box B = [0,L) x [0,M) x [0,N), far = (L-1, M-1, N-1), unit vectors e1, e2, e3, level |x| = x+y+z.  A domino joins levels t and t+1.
Fix a total order "<" on B in which a lower level comes first; ties are broken by a fixed rule.

**Region.**  Let T be a tiling of B and c a cell that is not the partner of an earlier cell.  R = all cells that are >= c and not partners of cells < c.
Put s = |c|.  R contains all cells of level >= s+2, the cells of level s+1 that are not holes, and some cells of level s.  In R the cell c is the first cell.

**Names near c.**  {i,j,k} = {1,2,3}.  d = c+e_i, g = c+e_j, f = c+e_k, p = d+e_j, b = d+e_k, h = g+e_k, r = p+e_k, l = p-e_k, u = l-e_j, v = l-e_i.
The *direction* of c in a tiling is its partner; only d, g, f can occur, because all lower neighbours of c have a lower level and are not in R.

## The reduction (proved)

**Link Claim (false in general, see the correction below).**  For every region R as above, with first cell c, join two directions d, g of c by a link if R has a tiling containing one of
- (a) c-d, g-p  (a flip);
- (b) c-d, g-h, b-r  (a trit);
- (d) c-d, u-l, v-g  (a trit).

Then all directions of c that occur in tilings of R are joined by links.

**Theorem R.**  If the Link Claim holds for B, then all tilings of B are connected by flips and trits.

*Proof.*  Show by induction on |R| that all tilings of R are connected inside R.  For |R| = 0 this is trivial.  Take R with first cell c.  Two tilings with the
same direction d of c both contain c-d.  Without it they are tilings of R - {c, d}.  This is again a region of the same kind: its first cell c' comes after c,
and every cell >= c' that is missing is the partner of an earlier cell, for the tiling of B that consists of T outside R and the new tiling inside R.
(If it is empty there is nothing to do.)  So they are connected by induction.
If d and g are linked, the tiling in the link has a flip or trit that turns c-d into c-g:
(a) c-d, g-p becomes c-g, d-p;  (b) c-d, g-h, b-r becomes c-g, h-r, b-d;  (d) c-d, u-l, v-g becomes c-g, v-l, u-d.
In (b) the six cells are the cube with corners c and r without f and p, in (d) the cube with corners c-e_k and p without these two corners, so both are trits.
Hence all tilings of R are connected.  For the first cell c = (0,0,0) the region is R = B.  QED

The claim is also necessary in this form: (a), (b), (d) are the only single moves that change the partner of c inside R.

## Sealed pairs

Take a region R with first cell c and a tiling T1 of R with c-d.  Assume d and g are cells of R and p is in the box.  Call the pair (d, g) **sealed** if no tiling of R contains c-d and g-p.
"Black" means level s+1, s+3, ..., "white" means level s, s+2, ....  D_i = far_i - c_i is the distance of c to the far wall in direction i.  Coordinates (a, b, m) are
relative to c in the order i, j, k.

Let Y = R - {c, d}, and let Z be the smallest set of blacks that contains T1(p) and contains T1(w) for every white w in Y next to a cell of Z.
Write N(Z) for the whites of Y next to Z.  Then T1 matches N(Z) with Z, so |N(Z)| = |Z|, and p is in N(Z).

**Lemma S.**  Let (d, g) be sealed.
1. g is not in Z, and Z meets the far walls i and j.
2. **Case I:** Z misses the far wall k.  Then Z = X := {level s+1, a >= 1, b >= 1}, N(Z) = X + e_k, c_k >= D_i+D_j-1 (same as s+1 >= far_i+far_j), no remaining cell of
   level s touches X, and every tiling of R contains the dominoes x - (x+e_k), x in X.
3. **Case II:** Z meets all three far walls.

*Proof.*
1. If g is in Z, there is a chain T1(p) = x0, w1, x1 = T1(w1), ..., xn = g with w_t next to x_{t-1}.  Replace p-x0, w1-x1, ..., wn-xn by g-p, x0-w1, ..., x_{n-1}-wn.
   This is a tiling with c-d and g-p (if n = 0, T1 is one already).  So g is not in Z.
   Suppose Z misses the far wall m.  Then x -> x+e_m maps Z injectively into N(Z): these cells have level >= s+2, so they are in R.  The sizes agree, so N(Z) = Z+e_m, and p-e_m is in Z.
   For m = i this cell is g, for m = j it is d, which is not in Y.  Both are impossible.
2. Now N(Z) = Z+e_k.  So l = p-e_k is in Z.  All cells of N(Z) have level >= s+2, so no remaining cell of level s touches Z.  If x is in Z and x+e_i is in the box, then x+e_i is in N(Z),
   so x+e_i-e_k is in Z, and the same holds for j.  Starting from l this gives X inside Z, and the last cell (D_i, D_j, 1-D_i-D_j) must be in the box, so c_k >= D_i+D_j-1.
   Conversely N(X) = X+e_k, because x+e_i = (x+e_i-e_k)+e_k.  So T1 matches X with X+e_k, T1(p) is in X, and X is closed.  Hence Z = X.
   In any tiling of R the blacks X use whites next to X, and these are the |X| cells X+e_k.  The k-coordinates of X+e_k add up to |X| more than those of X, and a partner of x has
   k-coordinate at most x_k+1.  So every partner is x+e_k.  QED

**Lemma W (c on the wall k).**  In Case I with D_k = 0, the directions d and g are not both possible.  So if f is outside the box, Case I causes no trouble.

*Proof.*  The statement is symmetric in i and j, so let D_j <= D_i.  Here m <= 0 everywhere.  Let J be the cells of R with a <= 0, except c.  Level >= s and m <= 0 give b >= 1 on J.
Let q = floor(D_j^2/4).  For a tiling T of R let n(T) be the number of dominoes (0,b,m) white - (1,b,m) black minus the number of dominoes (0,b,m) black - (1,b,m) white.
- *Balance.*  A cell of J has neighbors outside J only at a = 1, and g also has c.  No white of level s in J has a neighbor at a = 1, because that neighbor would be in X.  So
  #blacks(J) - #whites(J) = [c-g in T] - n(T).  If T1 contains c-d and T2 contains c-g, then n(T2) = n(T1)+1.
- *Upper bound.*  The whites (0,b,m) with b >= 1, m <= 0 and b+m even, >= 2, number sum over b of floor(b/2) = q.  So n(T) <= q.
- *Lower bound.*  Let S be the blacks with a, b >= 1, level l >= 3 (counted from s) and 2b >= l+1.  Let Q be the whites with a, b >= 1, level >= 4 and 2b >= level.
  A neighbor of S with a >= 1 has b >= 1.  It lies in Q, or it has level 2 and lies in X+e_k, which is used up by X.  A white (1,b,m) next to a black (0,b,m) also lies in Q or in X+e_k,
  since 2b >= 1+b+m.  So the blacks of S can use only Q and the whites with a = 0, and n(T) >= |S| - |Q|.
- *Count.*  Fix b and pair the level l of S (l odd, 3 <= l <= 2b-1) with the level l+1 of Q.  The row of S has D_i - max(1, l-b) + 1 cells and that of Q has D_i - max(1, l+1-b) + 1.
  (Here D_j <= D_i is used.)  The difference is 1 if l >= b+1 and 0 otherwise.  There are floor(b/2) odd l with b+1 <= l <= 2b-1.  So |S| - |Q| = q.
Hence n(T) = q for every tiling, which contradicts n(T2) = n(T1)+1.  QED

**Lemma W' (c off the wall, first step).**  In Case I with any D_k and D_j <= D_i, let J' be the cells of R with m <= 0 and a <= 0, except c, together with the cells of S and Q with m <= 0.  In every tiling
of R a black of J' is matched inside J', or to c, or straight up from m = 0 to m = 1.  *Proof:* the same neighbor check; the only new neighbors are those at m = 1.  QED

What this gives so far: if neither of two tilings with c-d and c-g has a domino between the layers m = 0 and m = 1, the part m <= 0 contradicts Lemma W.  So at least one of them
passes through the layers m >= 1.  The trit (b) is the shortest such passage, right next to c.  This is a first step, not a proof of Case I: whites of J' can still be matched to blacks outside J'.

**Lemma C (c next to two far walls).**  In Case I let D_i = D_j = 1 and D_k <= 3, let d and g both be possible, and let the cells c+e_i-e_j and c+e_j-e_i not be in R.
Then R has a tiling with c-d, g-h and b-r or b-f.  So d and g are linked, directly by (b) or through f.

*Proof.*  Here a, b <= 1 everywhere, X = {l}, and p is the partner of l in every tiling.  By Lemma W, D_k >= 1.  Let T1 contain c-d and T2 contain c-g.
The neighbors of g are c, p, h, c+e_j-e_i and c+e_j-e_k.  The last one touches l, so it is not in R.  Hence T1 contains g-h, and in the same way T2 contains d-b.
Let G = R - {c, d, g, l, p, b, h}, y1 = T1(b), y2 = T2(h).  Let D0 be the set of blacks y for which G - y has a tiling, and N0 the whites of G next to D0.  Then y1 and y2 are in D0.
- (*) If T is a tiling of G - y with y in D0, then T(w) is in D0 for every w in N0.  (Alternating paths that start at y reach exactly D0.)
- Suppose the lemma is false.  Then r and f are not in D0.  In G the only neighbor of r is (1,1,2).  Since r is covered by T1, D_k >= 2 and r-(1,1,2) is in T1 and T2.
  By (*) the cell (1,1,2) is not in N0, so (1,0,2), (0,1,2) and (1,1,3) are not in D0.
- The neighbors of b are d, r, f, (1,0,2), (1,-1,1), so y1 = (1,-1,1).  Likewise y2 = (-1,1,1).  So (1,-1,2) and (-1,1,2) are in N0.
- **D_k = 2.**  T1 covers (1,0,2) and (0,1,2) by whites outside N0.  Their neighbors are (1,1,2), which is used, (1,-1,2) and (-1,1,2), which are in N0, the cells in layer 3, which do not
  exist, and (0,0,2).  Two cells need (0,0,2).  Contradiction.
- **D_k = 3.**  The blacks (1,1,1), (1,0,2), (0,1,2), (1,1,3) are not in D0.  Outside N0 they have only the whites (1,1,2), (0,0,2), (1,0,3), (0,1,3).  So T1 matches these two sets of
  four with each other, and by (*) these whites are not in N0.  Hence (0,0,3), (1,-1,3), (-1,1,3) are not in D0 either.
  By (*) the partner of (1,-1,2) in T1 is in D0.  It is not (1,0,2) or (1,-1,3), and not y1.  It is not (0,-1,2), because then (0,0,2) would be in N0.  So it is (1,-2,2), and (1,-2,3)
  is in N0.  In the same way, with T2, (-2,1,3) is in N0.  So the three blacks (0,0,3), (1,-1,3), (-1,1,3), as far as they exist, have only the whites (-1,0,3) and (0,-1,3) left.
  The cell (0,0,3) exists.  If (1,-1,3) does not exist, then y1 does not exist either, and the same for (-1,1,3) and y2.  Three cells need two.  Contradiction.  QED

The holes play no role in the two counts: all blacks used there have level s+3 or more.

**Idea for larger D_k and for the other cases.**  Shifting a set of whites or blacks by e_1, e_2 or e_3 shows that a set with too few neighbors must contain a full chain of cells from any far wall
to any other far wall.  This holds for the part of G that stays connected to r outside N0, and for D0 with one exception that still has to be handled (the row (-t,1,t), or (1,-t,t)).  So two separate connected sets both touch all three far walls.
Seen along the direction (1,1,1), the region near the far corner is a triangle whose sides are the three walls, and two disjoint connected sets in a triangle cannot both touch all three sides
(the rule behind the board game Y).  What is missing: a reason why the two sets cannot pass over each other at different levels.  **This is an idea, not a proof.**

## Correction: the Link Claim is false (2026-12-16)

**Counterexample.**  Box 8x8x8, c = (6,3,6), distances to the far walls (1,4,1).  Every other cell of the level of c is already used, and the cells of the next level that are
still there are, in far-corner coordinates (next section), (0,0,5), (0,1,4), (0,2,3), (0,3,2), (0,4,1), (1,3,1), (2,3,0), (3,2,0), (4,1,0), (5,0,0).
The region has 46 cells.  Both c-d and c-g occur in tilings, f is a hole, and no link (a), (b), (d) exists.  The complete list of tilings reachable from c-d has 122 members and
none has c-g; from c-g it has 108 and none has c-d (`bad_component.py`, direct moves).  The rest of the box has a tiling in which every domino has its lower cell at the
level of c or below, so the region occurs for every order in which c is the last cell of its level.  (It does not occur in 7x7x7: there the rest cannot be tiled.)

This does not refute the theorem.  In the region the earlier cells are frozen; in the box they can move.
Adaptive orders do not obviously help.  "Cell nearest to a corner first" reaches states at t = 8 and 10 with three cells left where no cell is joined (`corner_first.py`; only
the holes were matched to earlier cells, not the rest of the box).  Theorem R is a correct implication with a false hypothesis.  Lemmas S, W, W' and C are statements about single
regions and are not affected.

## The new reduction: whole layers (proved)

**Far-corner coordinates.**  u = far - x, layer l = {u in B : |u| = l}.  Neighbors of u are u-e_m (layer l-1) and u+e_m.
For C inside layer t let R(t,C) be all layers < t together with C.  A **state** of (t,C) is a map M from C to layer t-1 with M(u) = u - e_m for some m, injective, such that
R(t-1, layer(t-1) - M(C)) has a tiling.  Join two states by a **link** if some tiling of R(t,C) with matching M has a flip or trit that leads to a tiling with matching M'.

**Layer Claim (false).**  For every t and every C, the states of (t,C) are connected by links. Connectivity here and below means every pair is joined, vacuously so for an empty set. At t = 0 use an empty layer -1 and the empty tiling.

**Theorem L.**  The Layer Claim holds for B if and only if, for all t and C, the tilings of R(t,C) are connected by flips and trits.  In particular it implies the theorem for B.

*Proof.*  In R(t,C) a cell of C has neighbors only in layer t-1, so each tiling consists of a state M and a tiling of R(t-1, layer(t-1) - M(C)).
Assume the Layer Claim and use induction on t.  For t = 0 the region has at most one cell.  For t >= 1, two tilings with the same M are connected by induction, and links join
different M.  Conversely, a path of flips and trits between two tilings gives a walk of links between their states after dropping repetitions. B itself is R(t,C) with t = |far| and C = {far} in u coordinates (x = 000).  QED

A link changes M at one cell of C (a flip, or a trit with one cell in layer t) or turns three cells of C around a hexagon (a trit with three cells in layer t).  Whether a link at c
from u-e_i to u-e_j exists depends only on c, i, j and the set (layer(t-1) - M(C)) + M(c), not on the rest of M.

**Two smaller claims.**  Call two states *adjacent* if they differ at one cell of C or by one hexagon turn (no tiling of the layers above is asked to have the move).
- **(X) Exchange Claim (false).** The states of (t,C) are connected by adjacency. This is about matchings in one layer and one matroid only.
- **(E) Escape Claim:** two states that differ at one cell are connected by links.

The Layer Claim is equivalent to (X) and (E). In a square the top level is a singleton. In a cube the level sizes are 1,3,3,1. Removing opposite corners leaves either one highest cell or the two middle triples. Conversely, three distinct cells of C in a six-cycle have distinct pairwise common neighbors one level up. Relative to one cell c the other two are c-e_i+e_j, c-e_k+e_h with i != k (the common neighbors are distinct). For these two also to be neighbors in the triangular lattice requires j = h. Thus they are the three cells q-e_m for q = c+e_j, and the partners are q-e_m-e_n for distinct m,n. These six cells give a trit even at a wall. Hence hexagon turns are links, and links between distinct states join adjacent states.

**Proposition 3 (shortest counterexamples to (X)).**  Let M1, M2 be states not connected by adjacency, differing at as few cells as possible.  Then one of these holds.
1. M1 and M2 differ by one closed cycle with at least 4 cells of C.
2. They differ by one path l0, c1, l1, ..., cn, ln with n >= 2, M1(ci) = l(i-1), M2(ci) = li, and for 0 < i < n the set H0 + li has no tiling above, where
   H0 = layer(t-1) - M1(C) - ln.
3. They differ by several paths, and switching any proper nonempty part of them gives no state.

*Proof.*  The edges of M1 and M2 at the cells where they differ form disjoint cycles and paths with both ends in layer t-1.  If some of these parts can be switched alone and the result
is a state M', then M' differs from M1 and from M2 at fewer cells, so it is connected to both. A cycle can always be switched because M(C) does not change. A cycle with two cells of C would give them two common neighbors in the preceding layer, which is impossible. A cycle with three cells is a hexagon. In case 2, switching c(i+1), ..., cn only gives a matching with complement H0 + li. QED

**Case 2 occurs.** In `PATHS.md`, 108 cells compete for 107 places inside a closed set and exactly one place outside. A specific cell is the one outside in one state and stays inside in the other. No adjacency changes that distinction. This suffices to refute the Layer Claim independently of (E).

## Facts for the proof (computed unless marked proved)

**Matroid proof.** On the cells of parity l in levels <= l, the sets matchable into the opposite parity form a transversal matroid. Contract all cells of that parity strictly above L_l. To check both that the contracted cells are independent and that a basis saturates the opposite parity, cut a box tiling at l, keeping edges with both ends at levels <= l. For odd volume one can tile all but u = far by pairing along axis 1 except the last slice, along axis 2 in that slice except the last row, then along axis 3. The omitted corner never lies strictly above L_l. The cut covers all levels < l, as needed. Thus the bases are exactly the tileable H. In free layers the forced size satisfies rho_0 = 0 and rho_l = |L_(l-1)| - rho_(l-1), giving floor((l+1)^2/4).

- **Matroid.**  The sets H in layer l whose region R(l,H) has a tiling are the bases of a matroid (proved: matchings of the whites, with the blacks above always used).  Without low
  walls its rank is floor((l+1)^2/4).  It is nearly uniform.  The conjecture that convex sets F = {v_m <= u_m <= a_m} and unions of two that overlap
  decide which H are bases is FALSE from l = 9 on (no exception for l <= 8).  See `COUNTING.md`: counterexamples, one proved step, the open Chain Lemma.  The earlier list of flats was incomplete.
- **Separation (proved).**  Let Q = R - c.  If a tight set E (as many whites as blacks that only see E, without d and g) separates d from g in Q, then d and g are not both possible.
- **Where a single last cell fails.**  With C = {c}, d and g both possible and no link: only c with far distances (1,1,t-2) for t = 6..10 and (1,2,t-3) for t = 8..10
  (`last_cell.py`, `corner_first.py` with CONTROL=1; random H).
  It never failed for a cell with a far distance 0.
- **How it escapes.**  Usually 3 moves: another cell changes its partner, c turns, the other cell changes back.  In the rest 3 or 4 other cells take part, 5 to 7 moves.

## What remains open after the counterexample

1. Connectivity of the complete box. The count in the counterexample assumes a fixed region. It would have to be reconsidered when dominoes can cross the boundary.
2. **(E)** for a sealed pair.  Case I: either the trit (b) or the way over f exists, or another cell can move first and open the triangle or the set that blocks the trit.
   Case II: nearly always link (d).
3. Low walls: the same two claims for layers cut by the walls u_m <= far_m of the box.  This is not a corner case.  Layer t has no wall only if t <= min_m far_m, so in an
   n x n x n box only n of the 3n-2 layers are free, and in a long thin box almost none. The proof of Lemma 2 in `COUNTING.md` uses three down-neighbors, which can fail next to a wall. See `PATHS.md` for the later tests of (X) with walls.

Lemmas S, W, W' and C cover part of (E).

## Earlier tests (exact matching computations, no certificates)

**Layer Claim** ("free" = no low walls)

| What | Result | Script, log |
|---|---|---|
| Every set C, free, t = 2, 3, 4, 5 | Connected for all 15, 207, 4,972 and 292,400 sets that have a tiling | `layer_claim.py t all` |
| Every set C in one layer of a box: 2x3x3 (t = 3), 3x3x3, 3x3x4 (t = 4), 2x4x4 (t = 4, 5), 3x4x4 (t = 5) | Connected | same, with `FAR` |
| Random sets C, free | Connected: 57,891 at t = 6, 326 at t = 7 | same |
| Sets with closed rings around missing cells | Connected: 44,872 at t = 6, 150 at t = 7 | `layer_attack.py ring`, `logs/layer_attack.txt` |
| Sets driven toward very few states | Connected: 267,383 at t = 6, 4,584 at t = 7, 11,839 in 5x5x5 at t = 7 | `layer_attack.py few` |
| 75 distinct regions (78 runs, 3 duplicates) where the Link Claim fails, t = 6 to 9, earlier cells placed at random and then as badly as possible | Always connected, 3 to 7 moves | `escape_many.py`, `escape_hard.py`, `logs/escape_*`, `logs/hard_*` |
| `layer_claim.py` against a full list of tilings with moves found directly, t = 2, 3, 4 | 205 of 205 sets agree | `layer_brute.py` |

**Link Claim** (false in general; these are the regions where it was seen to hold)

| What | Result | Script, log |
|---|---|---|
| Link Claim for all staircase regions (box minus a 3D Young diagram) and every choice of earlier partners, four orders | No failure for 2x2x4, 2x3x3, 3x3x3, 2x3x4, 3x3x4, 2x4x4, 3x4x4, 4x4x4 (exhaustive) | `order.py all`, `logs/order_all_*.txt` |
| Link Claim for random regions from a full box, two orders | No failure on 4x4x4, 5x5x6, 3x5x8, 7x7x8 | `slab.py` |
| Regions built around a large triangle X, distances D_i, D_j up to 4 and D_k up to 3 | 344,162 regions with two or three possible directions, no failure. In 299,625 of them c-d and c-g are both possible; D_k = 0 never occurs there, as Lemma W says | `stress_sealed.py`, `logs/stress_sealed_*.txt` |
| Counts in Lemma W and W' | Right on all 32,563 random tilings | `wall_lemma.py` |
| `linked` against brute force (all tilings listed, single moves found directly) on small regions | 9,415 link checks and 11,653 direction checks agree; all 11,653 regions connected | `brute_check.py` |
| Lemma C, with random holes and other lowest cells | Right in all 220,554 regions with both directions possible, D_k from 1 to 5. Proved only for D_k <= 3 | `lemma_c.py` |
| Cells where Lemma S excludes Case I and no ring exists | Flips alone are enough at all but 9 of 168,142 | `good_first.py` |

If f is outside the box or not possible, d and g were always linked directly.  If f is possible, at least two of the three pairs were linked.

## What did not work

Fixing all other lowest cells, or giving each of them two choices, is not enough: the lowest dominoes can form a long closed cycle that only turns as a whole
(`local_lemma.py random 4 4 4 60 1` finds a cycle of length 10).  Peeling one cell at a time with the later cells free avoids this, but the earlier cells are then frozen, and that
fails too (see the correction).  The Layer Claim lets every cell of the layer move.
