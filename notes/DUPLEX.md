# The funnel fails for simply connected duplexes

2026-12-19. No outside review. Run the Python commands from `code/twist/` with assertions enabled. Some need `python-sat`.

**F for two-floor boxes is proved in [FUNNEL.md](FUNNEL.md); for taller boxes it is open.** The statement with an arbitrary simply connected base is false. The smallest counterexample I found has 153 base cells. Its flip component contains one tiling of twist +1. Every one of its 28 trits raises the twist to +2. In particular every path from this tiling to twist zero must first increase absolute twist.

This is compatible with Milet's connectivity theorem. See §3.1, §3.5 and Lemma 3.13 of [the thesis](https://arxiv.org/abs/1503.04617). A trit changes a jewel's winding by one unit. It need not remove the entire contribution of a jewel wound around more than once.

## 1. A checkable counterexample

The complete tiling is [duplex.txt](../code/twist/duplex.txt). Run `python verify_duplex.py`. This standalone checker uses the standard library. It imports neither the search code nor any existing move or twist implementation. A SAT search suggested the ends of a diagonal pattern. The SAT results have no certificates and are evidence only. The explicit tiling and the finite checks below suffice for the counterexample.

Number sites from the lower left, starting at $(0,0)$. A dot is outside the region. A star denotes the vertical domino at that site. An arrow from $(x,y)$ to a neighbour gives a horizontal domino on floor $z=(x+y)\bmod 2$. Thus each arrow goes from an even cube to an odd cube. With this convention an even site has colour $+1$. Reversing both the arrow and colour conventions leaves their product unchanged.

**Region and covering.** The checker flood-fills the 153 sites and also their complement in the bounding rectangle with a one-site border. Both are edge-connected. No $2\times2$ square has just two diagonally opposite sites in the region. These checks exclude holes and pinches. The endpoints of the decoded dominoes cover precisely the 306 required cubes, each once. The checker tests adjacency and mutual partnership.

**Twist.** For each jewel at $(x,y)$ take a ray to the right at ordinate $y+1/2$. Moving the start up by half a unit crosses no projected edge, since the original vertex is a jewel. Each upward crossing counts +1 and each downward crossing −1. The nine jewels $(x,15-x)$ for $3\le x\le11$ have colour −1 and winding −1. The other four, $(2,10),(4,14),(10,2),(12,6)$, have colour +1 and winding −2. Therefore
$$
P(q)=-9q^{-1}+4q^{-2},\qquad P'(1)=9-8=1.
$$
The checker separately computes four times twist by the vertical shade formula. At a horizontal site let $b,t$ be the vectors from that site to its partners on bottom and top. The directed domino vectors have opposite parity factors on the two floors, so the upper-before-lower determinant is $\det(b,t)$. Sum this over sites. A perpendicular overlapping pair meets at just one site, and a parallel pair contributes zero. This agrees with four times the winding calculation on the tiling and on every tested neighbour.

**Case 1, flips in a vertical plane.** The two vertical dominoes or two parallel horizontal dominoes must fill a unit square of sites in an $xz$ or $yz$ plane. None does.

**Case 2, flips in one floor.** The corresponding square would lie in an $xy$ plane. None is filled internally either. For both cases the checker tries all three plane choices at every possible lower corner. Internal pairing is necessary and sufficient since the graph of the four cubes is a square.

**Case 3, trits.** A trit uses one domino in each coordinate direction. In their unit cube of sites each coordinate has three endpoints on each side. Thus the omitted vertices are opposite. Conversely deleting any opposite pair leaves an induced hexagon. If it is matched internally, every vertex has exactly one alternative neighbour on the hexagon and exchanging partners is the trit. The program tests all four deletions at each cube origin, requiring only the six used cells to belong to the region. Even if the origin is deleted, the cell above it remains in the hexagon, so the origin itself belongs to the duplex. Iterating over origins in the region therefore misses none. The checker recomputes both twists after every exchange. All 28 changes are +1.

Cases 1 and 2 make this a whole flip component. Case 3 excludes a down-trit in it. This proves the stated failure. Reflecting the floors gives the negative version.

**How the pattern works.** The long line of nine positive contributions is separated from the exterior by two narrow runs of winding −2. The four negatively contributing jewels at the ends cost eight units of twist. The absence of flips prevents exposing a central jewel. Removing one through five consecutive pairs of middle diagonals gives base sizes 140, 127, 114, 101, 88 and twists 0, −1, −2, −3, −4. The checker verifies these shorter tilings too. Global minimality is unknown.

## 2. What fails in a rectangle

Fill the missing sites of the $15\times17$ bounding rectangle with vertical dominoes. Twist remains +1. Let $A$ be the sum, over the unit faces of the site graph, of the absolute total winding. Initially $A=164$. This statistic can differ from the sum of individual unsigned cycle areas when orientations cancel.

| Move in this specific extension | Count | Change in twist | Change in $A$ |
|---|---:|---:|---:|
| Flip | 160 | 0 | 0 |
| Trit | 12 | +1 | −1 |
| Trit | 16 | +1 | +1 |
| Trit | 16 | −1 | +1 |

`verify_duplex.py` checks the table. Initially all 160 flips collapse pairs of exterior jewels into doubled edges. The projection with doubled edges erased stays unchanged. Any new flip using one of these doubled edges either leaves the projection unchanged or adds a circuit on a face incident to an exterior site. Its old winding is zero because the site is outside the original hole-free base. It increases $A$. A trit still needs an actual jewel and two perpendicular edges, so introducing doubled edges alone cannot introduce a new trit. Hence even allowing preliminary moves preserving this projection, the proposed step of shrinking while decreasing twist fails. **All 16 down-trits use extra space.** This extension passes F immediately.

A smaller warning about choosing a jewel is the $5\times5$ example in `check_funnel.py`. On the $4\times4$ face grid put winding −1 everywhere except the four corner faces, which have winding zero. The centre contributes +1 and its four neighbours contribute −1 each. All eight changes shrinking $A$ take twist from −3 to −2. A positive individual contribution does not guarantee that this jewel can be expelled first by shrinking.

## 3. Exhaustive duplex checks

`socks.py` tests both signs of F on every flip component. It also counts nonzero socks with no single sock flip reducing $A$ and checks for a trit reducing both $A$ and absolute twist there. The latter test passed in the small samples. Section 2 refutes it in general.

### Why the enumeration works

**Doubled edges.** Erase every length-two cycle, leaving two jewels. A choice of disjoint edges among the remaining jewels can be doubled on the two floors. Every such choice returns by vertical flips to the all-jewel choice on those vertices. The number of choices is calculated by leaving the first free jewel alone or pairing it with each free neighbour, then recurring. This is the weight of the projection.

**Face fields.** Give each unit face the winding of the sock, with zero outside. A missing corner of a face forces zero winding there since the base has no holes. At a vertex the four surrounding heights either coincide or use two consecutive values without alternating around the vertex. Indeed a cycle has one incoming and one outgoing edge at each vertex it uses. Conversely draw an arrow across each unit height difference with the higher face on the left. The rule just stated gives either no edges or one incoming and one outgoing. This reconstructs disjoint cycles, with a jewel at each constant vertex. The edge differences and exterior zero recover the field. Assigning edges to floors by parity then gives a tiling. The program assigns heights in order, checking the unit range for all incident pairs and excluding alternation when the last face is assigned. At a constant vertex it adds colour times height to twist. The packed integer key uses signed base-16 digits. In these runs the shorter span is below 16 sites, so the distance bound from the exterior gives $|h|\le7$.

**All move cases.** A flip in one floor or a trit changes the projected oriented chain by a single unit square boundary. Its field changes by one at one face. Conversely, for two valid fields differing in that way, each of the four sides is added or removed, with the removed sides all pointing consistently around the face. An unchanged edge off the face stays on its original floor. The following cases exhaust the old sides.

* **Zero or four.** A four-cycle is exchanged for four jewels by a flip in a floor followed by undoing the two doubled edges, or by the reverse sequence.
* **One or three.** On the one-edge side the two vertices opposite that edge are jewels, since both of their incident face edges appear on the other side. Double their common edge and flip the parallel pair in one floor. The reverse operation handles three edges.
* **Two opposite.** Their initial vertices have the same parity around the directed square. They lie in one floor and flip.
* **Two adjacent.** The old bend and the opposite jewel exchange positions. These are precisely the trits. They alone toggle the jewel mask on a pair of diagonally opposite sites.

Every trit in an actual tiling is represented since its two horizontal edges meet at a bend and cannot be parts of doubled edges. The program looks up each unit change once, checks the twist difference, unions flip neighbours and records which components have a trit toward zero. It uses neither a component-size cap nor SAT. For rectangles the sum of weights is independently checked by the broken-profile recurrence in `count.py`.

### Data

Use `python socks.py rect a b` for each row. The ranges include all intervening lengths tested. A span of one or two sites has no possible jewel of nonzero winding.

| Base | Tilings at the last length | Socks | Flip components | Nonzero components | Failures |
|---|---:|---:|---:|---:|---:|
| 3×3 through 3×11 | 3,312,866,080 | 2,851,443 | 45 | 40 | 0 |
| 4×4 through 4×8 | 2,573,281,769 | 3,670,107 | 49 | 40 | 0 |
| 5×5 through 5×6 | 692,276,437 | 1,559,149 | 33 | 28 | 0 |
| 4×5 separately | 535,229 | 7,455 | 9 | 8 | 0 |

`python socks.py poly 12` grows every edge-connected shape by one adjacent site at a time, identifying translations, rotations and reflections. Intermediate shapes with holes are retained for growth. The exterior flood fill filters the shapes tested. This gives 81,265 hole-free bases through area 12, including 18,385,932 tilings and 81,435 flip components, of which 170 have nonzero twist. No failures.

For larger areas it suffices to grow from a $3\times3$ square. A jewel with nonzero winding must have all eight neighbours in the base. A missing neighbour could be reached by an axial or diagonal unit segment from the jewel without crossing a cycle. From the missing site a path through missing sites leads to infinity, a contradiction. Every connected superset of the square can be grown from it. `python socks.py core 17` reproduces the same nonzero counts through 12 and tests the following additional bases containing a square.

| Area | Bases | Tilings | Flip components | Nonzero components | Failures |
|---|---:|---:|---:|---:|---:|
| 13 | 335 | 440,577 | 1,013 | 678 | 0 |
| 14 | 1,526 | 3,296,856 | 4,650 | 3,124 | 0 |
| 15 | 6,917 | 24,419,002 | 21,129 | 14,212 | 0 |
| 16 | 30,288 | 175,342,301 | 92,984 | 62,694 | 0 |
| 17 | 130,632 | 1,238,512,969 | 402,322 | 271,674 | 0 |

The observed range for the minimum area is 18 to 153 inclusive. The lower end relies on these exhaustive programs. The upper end needs only the separate certificate.

## 4. Further finite checks

**Validation.** `python check_funnel.py` checks the $4^3$ count 5,051,532,105, the eight trit shape/configuration signs, and the two isolated tilings at +2 in $2\times4\times4$. The $4^3$ SAT enumeration returns 24 isolated tilings with multiplicities 6, 12, 6 at twists −4, 0, +4. A regression test with both SAT bounds active on $2\times4\times4$ returns the same 26 tilings by count as direct enumeration, 24 at +1 and two at +2 with at most two flips. These SAT counts are uncertified evidence. See [TWIST.md](TWIST.md) for the corrected larger searches.

**Z1 on $4^3$.** `python z1.py` takes a saved isolated tiling and finds 12 distinct images under signed coordinate permutations. Each has twist zero and no flips. A second seed and one of its images have disjoint flip closures of size 283,044 each, by complete search using only squares. The script finds and checks walks to the all-vertical tiling from all 14 starts. Eight singleton walks have 18 moves, four have 26, and both larger components have 27-move walks. Each uses four trits and stays in $[-1,1]$. The initial tilings, moves and twists are checked directly. Calling this **all** twist-zero components uses Milet's Table 4.1 in Example 4.44. Under that classification the vertical tiling belongs to the remaining giant, since the eight disjoint $2^3$ subboxes already give $5^8=390625>283044$ distinct tilings in its flip component. In each subbox independently do nothing or flip the vertical pair over one of the four edges of its base.

**Three floors.** Run `python three.py 2 4`, `python three.py 3 4` and `python three.py 4 4`. The boxes have respectively 1,845, 117,805 and 10,885,344 tilings in 5, 5 and 37 flip components. All pass F. The last has 17 components at zero, one at each of ±1 and nine at each of ±2. The script branches on the first uncovered cube. It orders domino bits by that recursion and checks each alternating square or hexagon when the later matching is visited. The matching containing the first differing bit occurs first. The last chosen bit of the later pattern activates that move for all completions. The twist increment includes each pair once when the upper domino is chosen. Every move difference is checked, and component unions and trit exits are tracked separately. The final tiling count is checked by profile recursion.

The [three-floor paper](../paper/connectivity-3xMxN.pdf), Lemma 2.4 and Theorem 4.2, gives a push decreasing $\Phi=\sum|\psi|$ after flips in vertical planes. At a minimum of $\Phi$ in a nonzero flip component a push must end with a trit, since otherwise it would contradict minimality. Such a minimum has $\Phi>0$ by Lemma 3.3. The sign is the missing step. In `check_funnel.py` a $4\times4\times3$ trit sends $(\Phi,\mathrm{Tw})=(5,1)$ to $(4,2)$. The computation integrates the signed north-south edges along each row, where the straight target has none. This refutes automatic sign agreement for a decreasing trit. It leaves open the sign at a component minimum and the existence of a different push.

## 5. Reread and limits

I reread the certificate argument against the code, including the distinction between a doubled edge and an actual jewel, the opposite-corner deletions, the two sign conventions and the exterior of the padded example. The counterexample needs no classification of socks or SAT completeness. The larger enumeration programs have internal consistency checks and no outside review. I did not determine global minimality. F for rectangles is proved separately in [FUNNEL.md](FUNNEL.md). The $4^3$ component census was not recomputed. No general claim follows from the SAT samples.

**Rectangles.** The simplest completion immediately gives 16 down-trits, and [FUNNEL.md](FUNNEL.md) shows that no rectangular completion can shield the diagonal for a whole flip component. Any argument using only the original interior or requiring the first trit to shrink it misses these moves.
