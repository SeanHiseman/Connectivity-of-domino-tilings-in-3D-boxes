# Alternating cycles and free choice of the complementary tiling

## Results

Consider flips and trits on even-volume three-dimensional boxes. This paper gives necessary conditions on a counterexample without any assumption on the number or density of dominoes in a floor.

* If there is a counterexample, there is a signed sum over disjoint alternating cycles which is nonzero **for every tiling of the complement**, with exactly the same value each time. The outside tiling can be chosen anew at each step of a reduction.
* In a minimum-volume counterexample, a set $U$ of cycles witnessing such a sum has to obstruct a cut in every complementary tiling. In each direction of length $N$, partition the box into two-floor slabs and, for odd $N$, one end floor. If $t$ parts meet $U$ and $s=|U|$, then
$$
\lceil N/2\rceil + t\ \le\ s.
$$
A stronger bound uses the matching deficiencies in the individual parts. The proof also gives a finite test for obstructions of bounded support, even when smaller boxes are not known to be connected.
* A single cycle in a coordinate plane, of any length, cannot carry a nonzero difference independent of the complement. The same holds for **every eight-cycle**, including skew ones. In particular, a failure of connectivity across an eight-cycle would force a nonzero interaction with at least one other disjoint cycle.
* Connectivity is equivalent to a test in which one chooses a single complementary tiling for each family of disjoint chordless cycles. We prove the test in **every box** for families on at most seventeen vertices. These include single chordless cycles through length sixteen and pairs of eight-cycles.

Sections 1–5 are deductive. For base cases we use the known one- and two-floor connectivity results and the previously verified families from [Cuts in domino tilings of three-dimensional boxes](../notes/PC4168.md). Section 6 gives a new finite verification with a proof checker.

## 1. Eliminating the outside tiling

Vertices of the grid graph are unit cubes. A cycle is simple and even. It has two alternating matchings, numbered 0 and 1 in either order. A function $f$ on perfect matchings is invariant if it is constant under flips and trits. An indicator of a move component is an example.

For vertex-disjoint cycles $C_1,\ldots,C_r$ write $U$ for their union of vertices. Take a perfect matching $P$ of the graph outside $U$. Let $T(P,\epsilon)$ complete it by the indicated choice on each cycle. Set
$$
D_f(C_1,\ldots,C_r;P)=
\sum_{\epsilon\in\{0,1\}^r}(-1)^{\sum_i\epsilon_i} f(T(P,\epsilon)).
$$
Reversing one numbering changes only the sign. Call the largest $r\ge1$ with a nonzero such difference the order of $f$, taking zero if none exists. The order is finite.

**Lemma 1.** A function has order zero exactly when constant. At positive order $r$, every difference on $r$ disjoint cycles is independent of $P$.

**Proof.** The symmetric difference of two perfect matchings is a disjoint union of alternating cycles. Change them one at a time. If the function changes at all, one of the single changes has nonzero difference. For the second assertion use the same argument on two tilings of the complement. The change in the displayed sum at a single outside cycle is, up to sign, the difference on $r+1$ cycles, which vanishes. $\square$

In particular, for a disconnected box take a nonconstant component indicator and a nonzero difference at its order. In what follows a **witness** refers to such a nonzero difference at the order of an invariant, allowing real-valued invariants. Its support is $U$. At no point does Lemma 1 require that the two outside tilings be connected by the allowed moves.

**Lemma 2 (shortening).** Choose a witness of least support for a fixed invariant. Every cycle is chordless and has length at least eight. More generally let $p,q$ be opposite-color vertices on one cycle. Suppose an odd simple path $Q$ between them has its internal vertices outside $U$, and the graph obtained by deleting $U$ and the internal vertices of $Q$ is tileable. Then the length of $Q$ is at least the shorter arc length between $p$ and $q$.

**Proof.** A four-cycle or six-cycle gives zero after pairing the summands on its two choices. A planar $2\times3$ six-cycle and a bent six-cycle each switch by two flips along a chord. The remaining six-cycle type is a trit.

Suppose that $Q$ is shorter than both arcs $A,B$. Use Lemma 1 to choose the outside tiling with the internal vertices of $Q$ paired along the path. Consider the three odd paths $A,B,Q$ with common endpoints. Each can pair both endpoints along itself, leaving the other two paths to match just their internal vertices. The difference between choosing $A$ and choosing $B$ telescopes through choosing $Q$. After summing over the other cycles, the two terms are differences on the same number of cycles, with $A\cup Q$ and $B\cup Q$ respectively replacing the old cycle. Both supports are smaller, a contradiction. A chord is the length-one case. $\square$

The equal-length case is useful too. If $|Q|=|A|<|B|$, the term on $A\cup Q$ vanishes. Thus one may replace $A$ by $Q$ and preserve the nonzero difference up to sign. For an exterior path of length three the matching test asks only whether its middle edge occurs in some tiling outside $U$. After this replacement all exterior choices for the new support are again available.

## 2. Localizing a witness

A box has **property $P_s$** if some invariant has a witness on at most $s$ vertices. The order is unrestricted. This definition includes the requirement that the difference be taken at the order of that invariant.

**Lemma 3.** Let $B$ be a minimum-volume box with property $P_s$. Suppose a witness in $B$ uses at most $s$ sites. No proper subbox $A$ can satisfy all three conditions below.

1. At least one cycle lies in $A$.
2. Every cycle lies wholly in $A$ or wholly outside $A$.
3. Both $A\setminus U$ and $(B\setminus A)\setminus U$ are tileable.

**Proof.** Suppose that $k$ of the $r$ cycles are in $A$. Choose the two complementary tilings in condition 3, which is legitimate by Lemma 1. For a tiling of $A$, extend it by the chosen exterior and sum $f$ with alternating signs over the $r-k$ cycles outside $A$. This defines a function $g$ on all tilings of $A$, invariant under moves there. Each difference of $g$ on $k+1$ disjoint cycles is a difference of $f$ on $r+1$ cycles, hence zero. Its difference on the original $k$ cycles in $A$ is the nonzero witness. Thus $g$ has order exactly $k$, giving property $P_s$ in $A$. $\square$

The lemma applies in particular to a smallest counterexample to connectivity. In that case a fixed cut would also suffice by [the ordinary induction on volume](../notes/PC4168.md#1-a-reduction-allowing-all-three-axes). The signed sum lets us instead minimize volume with a prescribed support budget.

## 3. A bound in every direction

Take a box as in Lemma 3. Its sides have length at least three by the base cases. Fix a direction of length $N$ and partition into $p=\lceil N/2\rceil$ consecutive slabs, each of thickness two except for a possible single end floor. Each whole slab is balanced for the checkerboard coloring. In the odd case the transverse area is even. Write $H_j$ for slab $j$ with $U$ removed. Denote its numbers of black and white vertices by $b_j,w_j$, its maximum matching size by $\nu_j$, and put
$$
d_j=b_j+w_j-2\nu_j .
$$
Say a slab is occupied if it meets $U$.

**Theorem 4.** If $t$ slabs are occupied, then
$$
p-t\le\sum_j d_j\le |U|-2t .
$$

**Proof.** For a graph region $X$ write $h(X)$ for the number of black vertices left unmatched by a maximum matching. Its equivalent Hall formula is
$$
h(X)=\max_{S\subseteq X_{\rm black}}\bigl(|S|-|N_X(S)|\bigr).
$$
For completeness, any matching leaves at least the displayed deficit. From the unmatched black vertices of a maximum matching, search along unmatched edges to white vertices and matched edges back. No unmatched white vertex is reached, since the path to it would augment the matching. The reached black set attains equality.

Write $f_j$ for $h$ on the first $j$ punctured slabs, with $f_0=0$. Write $g_j$ for the corresponding **white** deficiency on slabs $j$ through $p$, with $g_{p+1}=0$. Taking separate matchings gives
$$
f_j-f_{j-1}\le b_j-\nu_j,\qquad
g_j-g_{j+1}\le w_j-\nu_j .
$$

We need a strict decrease on an unoccupied slab. In an intact slab every proper nonempty black set has strictly more white neighbors than its own size. Indeed the slab admits a Hamiltonian cycle. In a double slab follow a snake path in the base and return along its other copy. For a single rectangular floor of even area, orient it with an even number of rows, snake through all but the first column and return along that column. The two cyclic neighbor sets of a proper nonempty black set have equal size and are distinct. The same assertion holds with colors reversed.

Suppose slab $j$ is unoccupied. The prefix preceding it and suffix following it are each balanced after removal of $U$, because no cycle crosses either interface of this slab. If $f_{j-1}>0$ we claim $f_j<f_{j-1}$. Otherwise a Hall maximizing set in the enlarged prefix must have equality both in the old prefix and in the intact slab, with no extra neighbors across their interface. Its part in the slab is either empty or all black vertices. If empty, use no more black vertices in the remaining suffix. If full, use all black vertices of the remaining suffix. In the first case there are no new neighbors. In the second case all white neighbors back in slab $j$ were already counted, and the new white vertices number only as many as the added black vertices by balance. Both give a positive Hall deficit in the full complement of $U$, contrary to its tiling. The argument from the other end gives $g_j<g_{j+1}$ if $g_{j+1}>0$.

At least one of $f_{j-1},g_{j+1}$ must be positive. Otherwise both balanced sides tile, and the intact slab tiles separately. A side containing a cycle would violate Lemma 3. Thus each unoccupied slab contributes at most $-1$ to
$$
(f_j-f_{j-1})+(g_j-g_{j+1}).
$$
The sum over all slabs is zero because the whole complement tiles. The occupied slabs contribute at most $\sum_j d_j$. This gives the first inequality.

For the second, each occupied slab loses vertices of both colors. Every vertex in a double slab or a single end floor has at most one grid neighbor outside that slab, and two distinct cycle neighbors. In particular there is a cycle edge within each occupied slab. If $a$ black and $c$ white vertices were removed, every nonempty set of remaining black vertices was a proper subset before removal. Its deficit is at most $c-1$ by strict expansion in the intact slab. The empty set also satisfies this bound. The white bound is $a-1$, giving $d_j\le a+c-2$. Sum over occupied slabs. $\square$

**Corollary 5.** For fixed $s$, whether any box has property $P_s$ can be determined by a finite calculation on boxes of side lengths at most $2s-2$.

**Proof.** In a smallest such box $p+t\le |U|\le s$ and $t\ge1$ in every direction. For the finite test, assign a real variable to each move component. For each proposed order $r$ impose the linear equations saying that every $(r+1)$-cycle difference vanishes. This implies the same at every higher order by grouping terms. Check whether a difference on $r$ cycles supported on at most $s$ vertices is nonzero on this solution space. The coefficients are integral, so rational row reduction suffices. $\square$

The first inequality in Theorem 4 can be stronger than the side bound. For instance if every occupied punctured slab has a perfect matching, even one unoccupied slab is impossible. The argument works for either choice of the single end floor.

## 4. Planar cycles and eight-cycles

**Proposition 6.** If all cycles lie in one coordinate plane, their difference at the order of an invariant is zero.

**Proof.** For a one-floor box use planar connectivity. Otherwise take that floor and a neighboring floor. If the transverse area is odd, choose the aligned pair counted from the end, possible since the axial length is even. The rest of the box tiles separately. In the chosen pair put a fixed copy of the cycle matchings on the neighbor, and pair all columns outside the cycles between the floors. This single choice of the complement works for every orientation on the original floor. All completions are connected by two-floor connectivity, so their signed sum vanishes. Apply Lemma 1. $\square$

The same argument works if just one of the cycles can be included in such a pair with the remaining cycles and an exterior tiling entirely outside the pair.

**Theorem 7.** In an arbitrary even-volume box, let the difference of an invariant across a single eight-cycle be independent of the complementary tiling. Then the difference is zero. In particular no box has property $P_9$.

**Proof.** We assume a tileable complement. A chord splits an eight-cycle into a four- and a six-cycle by the path argument of Lemma 2. Planar cycles were treated in Proposition 6, whose proof needs only independence for the cycles under consideration. We can also assume all box sides are at least three.

A chordless nonplanar eight-cycle uses four steps along one axis $x$ and two along each of $y,z$. Its $x$-span is two, since otherwise it uses the whole unit cube and has a chord. Call the three $x$ levels $0,1,2$ locally. The cycle crosses each of the two intervening interfaces twice. On each end level the two incident crossing sites are joined by a path of at least two transverse steps. Indeed a single transverse edge would give adjacent sites on level 1 joined by a chord or by a closing four-cycle. There are only four transverse steps, so both end paths have length two and level 1 contains exactly two straight passages.

In the $2\times2$ transverse square $S$ these two passages use opposite corners. Denote the other two corners by $c,d$. The four sites left over in the $3\times2\times2$ block consist of both $c,d$ at level 1 and one of them at each end level.

* If the end vacancies are different, they pair with the level-1 vacancies.
* Otherwise call the common vacancy $c$. We have a three-site line over $c$ and the lone vertex $(1,d)$. Each of these two sets needs a neighbor outside the block. For $d$ this must be a step out of $S$ in $y$ or $z$. For $c$ it might instead be an axial step if the box extends in $x$.

We now construct a tileable $3\times3\times4$ subbox, up to axis permutation, containing the cycle, with the cycle complement inside and the region outside both tileable. Here and below a length-four interval aligned in an even axis starts at an even index in zero-based coordinates. Any three consecutive sites in an even interval of length at least four are contained in such an aligned interval.

**Case 1. The box has at least four levels in $x$.** Extend the three levels to four, aligned if the $x$ length is even. Take a transverse $3\times3$ rectangle containing $S$, including an exit from $d$ in the common-vacancy case. The resulting subbox has tileable exterior. First extend its transverse rectangle to the full base using parallel $x$ dominoes on the added four-site lines. The remaining end pieces tile by alignment if $x$ is even, or by even transverse area otherwise.

In the different-vacancy case use the two pairs already described, tile the extra copy of $S$ internally, and pair the remaining columns along $x$. For common vacancies denote the extra level by 3, reversing $x$ if needed. Pair $(0,c)$ with $(1,c)$, and $(2,c)$ with $(3,c)$. Choose a transverse exit direction from $d$. Of the two neighbors of $d$ in $S$, call the one along the other coordinate $e$. In the extra level match $d$ to its neighbor other than $e$. Both $d$ and $e$ have exits in the chosen direction to adjacent sites $d',e'$ in the added part of the rectangle. Match $(1,d)$ to $(1,d')$ and $(3,e)$ to $(3,e')$. In the two four-site columns over $d',e'$ pair the two sites at level 0 to one another, pair $(1,e')$ to $(2,e')$, and pair $(2,d')$ to $(3,d')$. Every other four-site column pairs axially.

**Case 2. The box has exactly three levels in $x$.** One transverse length is even, say $y$. Take an aligned length-four interval in $y$ and a length-three interval in $z$ whose product contains $S$. In the common-vacancy case choose them to include an exit from each of $c,d$, one in each direction. This is possible because each corner needs an exit, and each axis has room on at least one side of $S$, available to one of the two opposite corners. These two facts give distinct axes for the two exits. The subbox exterior tiles as above, now extending along the even $y$ interval.

The remaining transverse region $Q=(4\times3)\setminus S$ is connected and tileable. The column outside the two columns of $S$ joins all remaining rows. Number the four rows along $y$. If $S$ uses the first or last two rows, tile the other two rows together and pair the two remaining sites. If it uses the middle two, pair two sites along each outer row and tile the remaining four-site column.

For different vacancies, finish the block internally and tile each copy of $Q$. For common vacancies, pair $(1,c)$ with $(2,c)$. Match $(0,c)$ and $(1,d)$ to their chosen exits in the corresponding copies of $Q$. Tile the level-2 copy of $Q$ separately. On levels 0 and 1 the two occupied exit sites are of opposite colors and have distinct transverse coordinates. Take a simple path in $Q$ joining those coordinates. The double copy of the path has a perimeter cycle through all its sites. Removing two opposite-color sites leaves even paths, which tile. Pair all other sites between the levels.

In both cases we can now choose this exterior in the original difference. The two orientations inside the subbox are connected by the $3\times3\times N$ result at $N=4$. Hence the difference is zero.

Finally a nonzero difference cannot involve a four- or six-cycle, and two cycles of length at least eight require at least sixteen vertices. This proves the assertion about $P_9$. $\square$

**Corollary 8.** Suppose two tilings differing around an eight-cycle or a planar cycle belong to different move components. Then there is a disjoint cycle on which changing the outside tiling alters that first difference for a component indicator.

**Proof.** For the indicator of one of the two components the initial difference is nonzero. The explicit completions above give difference zero. Pass between their exterior matchings by abstract alternating-cycle exchanges. One of those exchanges must change the difference. This exhibits a nonzero second difference, without claiming that the outside exchange is an allowed move. $\square$

## 5. A criterion with a freely chosen complement

Call a family of vertex-disjoint chordless cycles of lengths at least eight **admissible** if its complement is tileable. A complementary tiling is **favorable** if all $2^r$ choices on the cycles give tilings in a single move component of the full box. The paths may change the complement. The choices have to use the same complement at their endpoints.

**Theorem 9.** The following three statements are equivalent for a fixed box.

1. The box is connected by flips and trits.
2. Every nonempty admissible family has at least one favorable complementary tiling.
3. For every nonempty admissible family there are a complementary tiling and one cycle such that switching that cycle preserves the move component for every choice on the other cycles.

**Proof.** The first two implications are immediate. If connectivity fails, take a component indicator and a witness of least support at its order. By Lemma 2 the family is admissible. Use the complement from statement 3. Pairing summands which differ on the specified cycle makes the difference zero. This contradicts Lemma 1. $\square$

Here is a more local way to apply this argument. Suppose a specific nonzero difference is observed on an admissible family. If a favorable complement exists, changing to it forces that difference to change. Decompose the change of exterior into alternating cycles, splitting any chorded cycle by a chord as in Lemma 2. This decomposes the change into single chordless cycle switches, possibly using intermediate matchings. At least one switch changes the difference. It has length at least eight by invariance, and it provides a larger admissible family with a nonzero difference. This explains why the two-cycle test cannot in general be replaced by testing the cycles separately.

**Lemma 10.** For a fixed support budget $s$, suppose a smallest-volume box has an admissible family on $u\le s$ sites with no favorable complement. Each side has length at most $2u-2$.

**Proof.** An internal cut separating the box into pieces, with no cycle crossing it and with the punctured pieces tileable, is impossible. Each smaller piece containing cycles would have a favorable complement by the choice of the box. Piecewise paths would then work simultaneously, in the sense that one can perform them successively with the other piece fixed. Likewise, if a proper subbox contains all cycles and its punctured interior and unpunctured exterior tile separately, use a favorable complement in the subbox and hold its exterior fixed. These are the only localization facts required for the slab count in Theorem 4. The same proof gives $\lceil N/2\rceil+t\le u$, yielding the bound. $\square$

In particular testing statement 2 through a given support budget has a finite range in **all three dimensions**, regardless of how large the original boxes are.

## 6. The first interacting case

**Theorem 11 (computer-assisted).** In every even-volume box, every admissible family on at most seventeen sites has a favorable complementary tiling. This includes every single chordless cycle of length $8,10,12,14,16$ and every pair of vertex-disjoint chordless eight-cycles with tileable complement.

**Reduction.** Suppose the theorem fails and choose a smallest-volume failing box. The two sides of the calculation are the cycle positions and the six distances from their bounding box to the faces of the actual box. Lemma 10 bounds every side. We can exclude boxes known to be connected, including the seven families of [the earlier paper](../notes/PC4168.md), once we know the complement tiles. A family contained in one plane is settled by Proposition 6.

For two eight-cycles we also have a bound on their relative offsets. Suppose that in some projection the last site of one and first site of the other differ by at least four. There are at least three empty planes between them. Choose a cut leaving at least one of those planes on each side. There are at least two consecutive choices, so when the transverse area is odd we can use an even cut position. Both boxes have even volume.

Each cycle has a favorable completion on its side. For a planar cycle use Proposition 6, taking a neighbor of the cycle plane within the piece. For a skew cycle use the construction of Theorem 7. All sites one step outside its bounding box which were in the original box remain available on its side of the cut. In particular the exits required by that construction still exist. The skew cycle spans at least two sites along each axis, so each dimension in its piece is at least three. If its length-three direction originally had room for an extra level, it still does. If it had exactly three levels, the piece still has an even transverse dimension. Thus the constructions apply, contradicting failure. We need consider at most two empty planes in each projection.

### Exhaustion of shapes

The checker starts at a turn, placing the corner at the origin and its two neighbors at the positive unit vectors on the first two axes. Every grid cycle turns, and the signed permutations of axes realize this choice. Extend one end by unused neighbors, avoiding adjacency to earlier sites except the predecessor and the fixed other end. Adjacency to that end forces immediate closure by chordlessness. The remaining path length bounds the Manhattan distance to it. Normalize completed sets by translation, and discard repetitions under the 48 signed permutations. A chordless cycle is determined by its vertex set.

For pairs, keep the first shape up to symmetry and try every orientation of the second. If their normalized largest coordinates on one axis are $a,b$, the translation of the second origin on that axis ranges from $-b-3$ through $a+3$ by the preceding bound. Reject intersections. In identifying repetitions the two vertex sets are kept separate, with a common translation and symmetry and with their order immaterial.

### Exhaustion of box positions

For a fixed shape take the six nonnegative margins between its bounding box and the box faces. Split by their individual parities. For each parity vector begin with just zeros and ones. Every candidate in that branch is obtained by adding two to individual margins. This preserves the parity of the box volume. Exceeding the side bound of Lemma 10 rules out every further box in that branch.

At each visited box the checker accepts only one of the following certificates.

* **A Hall deficit.** A monochromatic set of unremoved vertices has strictly fewer remaining neighbors than its size. Every tileable enlargement must therefore increase at least one margin on a face touched by that set. Recurse on adding two to each such margin in turn. If no face is touched, the whole branch is impossible.
* **A tiling with a cut.** A perfect matching of the complement is supplied. A specified internal plane crosses neither a cycle nor a matching edge. This excludes the current box by the argument of Lemma 10.
* **A tiling in a connected box.** The same perfect matching check applies, and the dimensions must belong to the previously proved families or have a side at most two.

In both tiling cases **every strictly larger box in the branch is also excluded**. Each extra two layers can be filled by straight dominoes across those layers, leaving the current box as a proper subbox with tileable exterior. Its favorable complementary tiling exists by minimality. This also permits reuse of a checked tileable box reached in another branch with the same margin parities. Every recursive step increases a margin, and skipping a previously checked margin vector therefore requires no assumption about a later step.

### Reproduction and proof checking

Run the following command from `code/cycles` with Python 3. It uses only the standard library.

~~~powershell
python -B cycle_check.py
~~~

[cycle_cert.py](../code/cycles/cycle_cert.py) proposes either a Hall set or a list of dominoes with a proposed cut or connected base case. It uses an alternating-path search on integer site labels. [cycle_check.py](../code/cycles/cycle_check.py) generates the shapes and boxes and checks the certificates in ordinary triples of coordinates. It independently constructs the neighbors of a proposed Hall set, checks its color and membership, and chooses the branches itself. For a proposed matching it removes both sites of each unit edge from a fresh set of required sites and requires the remaining set to be empty. It also checks all cut conditions or the previously established dimensions. The search procedure's choice of augmenting paths, its integer encoding and its claims about matchability are not assumptions of the proof.

The run completed on the following shape lists. The counts describe the search before the planar case is skipped. Only exhaustion with valid certificates is used.

| Cycle lengths | Shapes up to symmetry |
|---|---:|
| 8 | 3 |
| 10 | 11 |
| 12 | 77 |
| 14 | 606 |
| 16 | 6,465 |
| 8 and 8, within the projection bounds | 7,242 |

All possibilities for the smallest failure have been excluded. This proves Theorem 11. $\square$

## 7. Consequences for arbitrary component obstructions

**Corollary 12.** No box has property $P_{17}$. More specifically, in a minimum-volume counterexample let $f$ be a component indicator. Any particular chordless cycle switching two tilings with different values of $f$ belongs to a family with all of the following properties.

1. The cycles are pairwise vertex-disjoint, chordless, and of length at least eight.
2. The signed difference is nonzero and independent of the complementary tiling.
3. The union $U$ has at least 18 sites, and satisfies $|U|\ge \lceil N/2\rceil + t$ for the slab partitions in each direction of length $N$.

**Proof.** For the first assertion, a least-support witness at the order of an invariant is chordless by Lemma 2. On at most seventeen sites the favorable complement from Theorem 11 contradicts Lemma 1.

For the more specific assertion, start with the indicated nonzero single difference. Whenever the current difference depends on the exterior, use the chordless exterior exchanges of Section 5 to extend the family while keeping the original cycle. Each step uses additional vertices, so this ends with a difference independent of the complementary tiling. By Theorem 11 its support has at least eighteen sites. In a minimum-volume counterexample a cut avoiding the cycles and respected by a complementary tiling would put all orientations in one component by connectivity of both smaller boxes. This suffices for the slab argument of Theorem 4, even if the final family has fewer cycles than the order of $f$. $\square$

Every pair of tilings can be joined by abstract chordless cycle exchanges by splitting chords. Thus in any disconnected box at least one chordless exchange separates components. If such an exchange has length at most sixteen, the proof forces it to interact with other disjoint cycles. For example, in the eight-cycle case the additional cycles must use at least ten more vertices in total.

**Status.** Theorem 9 permits a freely chosen complementary tiling, even if changing the actual exterior by legal moves is impossible. Theorem 11 settles this criterion through seventeen sites. It does not show that a switch of length sixteen works with an arbitrary prescribed exterior.
