# Sparse interior floors in domino tilings of boxes

## Results

Write $D$ for a rectangle of grid sites and number the floors of $D\times[0,N)$ from zero. A horizontal domino is parallel to $D$. All equivalences allow flips and trits in the original box. A cut at height one means that no domino joins floors zero and one.

* **Any height $N\ge3$.** Suppose $D$ has even area and both dimensions at least four. If floor one has at most one horizontal domino, a cut at height one is reachable. The argument allows arbitrarily many such dominoes under a separation condition given below.
* **Height three, arbitrary rectangle.** All tilings with at most six horizontal dominoes on the middle floor belong to the component of the tiling parallel to any chosen even side of $D$. A path may pass through tilings with more than six middle dominoes. Sections 10–19 also constrain positive minima of arbitrary size. In particular, a group of six at site distance at least 272 from all other middle edges can be split into isolated edges in at most 600 rounds.
* **Cut at height two for any $N\ge3$.** Section 20 allows odd-area bases and arbitrarily many well-separated groups of up to six edges on floor one. The groups must also stay clear of the rectangle of dominoes crossing from floor two to floor three. For just $m\le3$ edges it suffices to separate the two sets by $m$ units along one coordinate.

The first result is by hand. The later results use two independent finite checks involving at most twelve middle sites, regardless of the area. None assumes the general connectivity conjecture.

## 1. Clearing the end of a box

Let $M$ be the horizontal matching on floor one and $C$ its endpoints. On floor zero every site of $C$ is matched horizontally. Call the edges incident to $C$ there $B$. **Every other horizontal edge on floor zero can be removed without changing $M$ or $B$ at the end of the operation.** Indeed the two sites immediately above it are matched upwards. Flip those two vertical dominoes to two horizontal copies, then flip the copies on floors zero and one to verticals. Repeat until the only bottom edges are $B$. Every remaining bottom site is now matched upwards. In particular any perfect matching of the complement of $V(B)$ can be installed by flips to make the cut.

**Theorem 1.** Suppose $D$ is partitioned into even-area rectangles. A rectangle containing sites of $C$ must have both dimensions at least four, contain just one edge of $M$, and contain the entire bottom edges incident to its endpoints. Require every edge of $M$ to lie in one rectangle. Then the cut at height one is reachable.

**Proof.** After clearing the bottom as above, work separately in each rectangle. An empty one is immediate. Write $uv$ for its middle edge. If $uv$ occurs on the bottom too, flip the two copies away. Otherwise the bottom edges are $xu,vy$. The path $x,u,v,y$ consists of four distinct sites. If it goes around three sides of a square, flip the bottom edges and then cancel $uv$.

If it turns twice without making a square, put $w=v+x-u$. The unused corner $w$ of the square on $x,u,v$ belongs to the rectangle and is matched vertically. A trit on the bottom $xu$, the upper $uv$ and the vertical at $w$ leaves bottom $xw$, upper $wv$ and a vertical at $u$. Thus the new path $x,w,v,y$ turns once. It remains to complete the bottom matching for a straight path and for a path with one turn.

Orient the long direction horizontally and write $W,H$ for the rectangle dimensions.

* A straight path occupies four consecutive sites of one row. Use two consecutive rows including it, aligned with the pairs of rows counted from the bottom if $W$ is odd. Match the four opposite sites horizontally and the remaining columns of this band vertically. The rows outside the band tile horizontally for even $W$ and in pairs for odd $W$.
* A path with one turn occupies a row of three and one site at an end of the next row. Match the remaining two sites of that $3\times2$ block. Complete the two rows vertically outside the block. This suffices for even $W$, or when those rows form an aligned pair for odd $W$. In the remaining case $H$ is even and there is a row on each side of the band. Extend the block by one column on either available side to width four, tiling the added column vertically. Tile the four sites directly above and the four directly below horizontally. Complete the four-row band vertically outside this square. The rows beyond the band come in pairs.

All added edges are installed on pairs of verticals. This proves the cut. $\square$

Taking one rectangle proves the first result. One can first apply the [vertical flip normal form](../notes/AXIS.md) and test the latest placement. In that placement all horizontal dominoes on floor one have a chain reaching the top. The test is therefore applicable even when the input has many more horizontal dominoes there. Reflection gives the other end.

## 2. Height three and the square move

Now $N=3$. The area of $D$ is even. Let $m=|M|$ and use $B,T$ for the horizontal edges touching $C$ on the bottom and top floors. Each site of $C$ is matched horizontally on both outer floors. Each site outside $C$ is matched horizontally on exactly one outer floor. An outer edge missing $C$ entirely can switch outer floors by the two flips in Section 1. Call this a slide.

Fix a component and minimize $m$ in it. A slide is allowed in this argument because its final value of $m$ is unchanged. An edge of $M$ cannot occur on either outer floor at a minimum, since it would cancel by a flip.

**Lemma 2 (pivot).** Let $uv\in M$, let $t$ be a perpendicular unit step and put $x=u+t$, $y=v+t$. Suppose $ux$ occurs on outer floor $A$ and $y$ is not incident to any edge recorded on $A$ in $B$ or $T$, respectively. Then a move preserving $m$ replaces $uv$ by $vy$ and $ux$ by $xy$.

**Proof.** Rectangularity puts $y$ in the box. It is outside $C$. If it has an unrecorded horizontal edge on $A$, slide that edge to the opposite outer floor. Now $y$ is matched vertically to $A$. Apply the trit of Theorem 1. This works even if $x$ itself belongs to $C$. $\square$

Three exclusions follow for the square $uvyx$.

1. If $xy\in M$, neither $ux$ nor $vy$ can occur on an outer floor. Flip the middle square to get a cancellation.
2. The edges $ux,vy$ cannot occur together on the same outer floor. Flip there to get a cancellation.
3. If $ux,vy$ occur on opposite outer floors, then both $x,y$ belong to $C$. For instance, if $y$ is outside $C$, its only horizontal edge is $vy$, so pivot using $ux$. The new middle $vy$ cancels. Interchange the ends for $x$.

## 3. Diagonal motion

Call a middle edge isolated if no endpoint is grid-adjacent to any endpoint of another middle edge. Connectivity of a set of middle sites always refers to grid adjacency.

**Lemma 3.** At a minimum, an isolated edge determines one of the coordinates $s=x+y$ and $s=x-y$. If the edge spans values $a,a+1$ in that coordinate, other middle sites must occur at values at most $a-2$ and at least $a+3$.

**Proof.** At each end the two outer partners are distinct, since neither is in $C$. Each end has three possible directions excluding its mate. The ends cannot both use the same transverse direction, by the square exclusions. Thus each uses its outward collinear direction and one transverse direction, with the two transverse directions opposite.

Up to symmetry let $u=(0,0)$, $v=(1,0)$, with $u$ using west and north, $v$ east and south. Take $s=x+y$. Suppose every other middle site has $s\le2$. Pivot using the north edge of $u$, targeting $y=(1,1)$. The target cannot be in $C$ by isolation. Besides $v$ and the north neighbor of $u$, its neighbors have $s=3$, so none can obstruct the pivot. The north neighbor of $u$ is outside $C$.

The new edge from $v$ to $y$ is still isolated. At $v$ the east and south partners are unchanged. At $y$ the west partner is prescribed by the trit, so the other partner must be north by the same direction rule. This is the initial pattern with the coordinate axes interchanged and translated one step. The other middle sites have not moved. The upper endpoint value has increased by one, so the hypothesis for the next step holds again. Iteration contradicts finiteness. A half-turn gives the lower bound. All required transverse sites exist because the pivot uses an existing arm of a square in a rectangle. $\square$

**Corollary 4.** If $1\le m\le3$ at a component minimum, $m=1$ is impossible and $C$ must be connected.

**Proof.** A disconnected set of at most three edges has an isolated edge. If all other edges form one connected set, its at most four sites span at most three units of either coordinate, whereas Lemma 3 requires five. If all three edges are isolated, two use the same coordinate. In that coordinate, among three unit intervals, only the interval strictly between the other two can have sites beyond it on both sides. This excludes two such intervals. A single edge has no blockers at all. $\square$

The next consequence applies without a bound on the number of middle dominoes.

**Proposition 5 (extreme midpoints).** In every tiling attaining a positive component minimum, there are nonisolated middle edges. The axis-aligned bounding rectangle of their midpoints contains the midpoints of **all** middle edges.

**Proof.** Use coordinates $s=x+y$, $t=x-y$ on edge midpoints. Manhattan distance of planar points equals the maximum of their two coordinate differences in absolute value. Call an isolated edge an $s$-edge if its motion in Lemma 3 is along $s$, and similarly for $t$.

For an isolated $s$-edge $e$, there is another middle edge $f$ satisfying
$$
s(f)-s(e)\ge 2,\qquad |t(f)-t(e)|\le 2,
$$
and there is one satisfying the reversed longitudinal inequality. Indeed, attempt the forward walk of Lemma 3 up to the first step where one of the two forward neighbors of the target is another middle site. Such a step must occur by finiteness. Until then the midpoint advances by one in $s$ and keeps its $t$. The target differs from the current midpoint by $3/2$ in $s$ and $1/2$ in absolute $t$. The other site is one step farther forward, and its edge midpoint differs from it by $1/2$ in each coordinate. The backward calculation is identical. Call such edges witnesses on the two sides.

An isolated $s$-edge and an isolated $t$-edge cannot witness each other. That would require both absolute differences to equal two. With the first edge in the position of Lemma 3, the second is horizontal with its midpoint two steps east, west, north or south. East and west contradict isolation. Two steps north, its left endpoint uses the same outside site $(0,1)$ as the first edge. Two steps south, the right endpoints compete for $(1,-1)$. Both are impossible since an outside site has only one horizontal partner.

Consider an edge whose midpoint is rightmost. If it is an isolated $s$-edge, take its forward witness. Its change in the ordinary horizontal coordinate is $(\Delta s+\Delta t)/2\ge0$. Rightmostness forces equality, so $\Delta s=2$ and $\Delta t=-2$. The witness lies two steps directly north. If it is isolated, it too must be an $s$-edge by the forbidden geometry just proved. Repeat. Finiteness forces a nonisolated edge on the same rightmost line. Starting with an isolated $t$-edge instead makes the chain go south. Reflection and exchange of axes prove the claim for all four extreme lines. $\square$

## 4. Eliminating the connected cases

**Lemma 6 (finite check).** For $m=2,3$ there is no nonempty collection of connected records $(M,B,T)$ satisfying the square exclusions and closed under the following rules. Closure means that for every move at least one of its listed successors belongs to the collection.

* Flip two recorded parallel edges bounding a unit square in any one matching. Drop outer edges no longer incident to $C$.
* Perform any pivot of Lemma 2. On the opposite floor, if the new middle site $y$ already had a recorded partner, keep it. Otherwise list all choices of a grid neighbor $z$ of $y$ outside $V(B)\cup V(T)$ as its partner. Add the pair before dropping the outer edges not incident to the new middle sites.

We require each record to have the projected matching properties of Section 2, including no outer copy of a middle edge. The rules allow the entire square lattice for unobserved partners. An empty choice list cannot witness closure.

**Why these rules suffice.** In a real tiling the missing partner in the second rule belongs to an edge missing $C$ entirely. Neither endpoint of this edge belongs to either recorded outer matching. The slide, if needed, puts it on the opposite floor. Thus one of the listed successors describes the actual result. All other new outer incidences are determined, as the only newly included site is $y$. Ignoring the boundary when listing partners adds possibilities. The move itself only needs an existing square, guaranteed by Lemma 2. Consequently, if the minimum were two or three, the records of *all* minimum tilings, taken up to translation and square symmetries and exchange of the two outer floors, would give such a collection by Corollary 4.

**Verification.** Both programs described in Section 7 test the rules recursively. A record survives zero rounds if it meets the geometric conditions and the exclusions. It survives $r+1$ rounds if it passes these initial tests and for every move there is a successor surviving $r$ rounds. Any closed collection would survive every round by induction. The pair test eliminates all records within four rounds. The three-edge test eliminates all records within eight rounds even when a touching pair and a singleton at distance two or three are admitted, as detailed in Section 11. Allowing these extra successors only makes survival easier. $\square$

## 5. Connectivity with at most three middle edges

**Theorem 7.** In a box of height three, every tiling with $m\le3$ is connected to the all-parallel tiling along an even side of $D$.

**Proof.** Its component minimum is at most three. Corollary 4 and Lemma 6 force it to be zero. Then the entire projection consists of horizontal edges missing $C$, one incident to each site. Slide them all to the bottom. The top two floors now consist of vertical dominoes. Flip these in pairs along the chosen even direction. The bottom rectangle can be brought to the same parallel tiling by planar flips. $\square$

The proof also gives a reduction procedure. Apply a square reduction if available. Otherwise follow an isolated edge in the unblocked direction in Lemma 3 when Corollary 4 applies, or choose a move witnessing deletion in the finite check. For a record deleted in round $r$, the actual successor either violates a necessary condition or was deleted earlier. The impossibility arguments only use moves ending at the same or a smaller $m$. A slide temporarily adds one middle domino.

## 6. A finite bound for the next case

**Proposition 8.** If a component minimum is four, in every minimum tiling the eight middle sites have Manhattan diameter at most eleven. In particular one need only consider middle sets in a $12\times12$ square up to translation.

**Proof.** Partition the middle edges into clusters by adjacency of their sites. Four singleton clusters are impossible by Proposition 5.

* **Two singletons and a pair.** The two nonisolated midpoints are at Manhattan distance at most two. Their bounding rectangle has Manhattan diameter at most two, and contains both singleton midpoints by Proposition 5. Yet the witnesses on the two sides of either singleton must differ by at least four in its motion coordinate.
* **A triple and a singleton.** The six sites of the triple have diameter at most five. Lemma 3 forces them to attain the two extreme required values exactly, $a-2,a+3$ for a singleton spanning $a,a+1$. Thus the first forward step already sees a forward neighbor of the target in the triple. That site is at distance two from the leading endpoint. The combined diameter is at most $1+2+5=8$.
* **Two pairs.** If their minimum site distance is at least six, play the four-round elimination of Lemma 6 on one pair alone. Before each move the distance is at least three, since a pivot adds a site adjacent to a retained endpoint and a flip preserves the site set. The other pair cannot occupy the pivot target or have a recorded arm ending there. An unrecorded partner in the local calculation therefore includes the actual choice after a slide. A square reduction would contradict minimality. The only remaining outcome is that the chosen pair splits within four moves, while it is still at distance at least two from the other pair. This gives the excluded two-singleton case. The gap is thus at most five, giving diameter at most $3+5+3=11$.
* **One cluster.** Its diameter is at most seven.

This proves the bound. $\square$

## 7. Four middle edges and reproduction of the checks

**Theorem 9.** Every tiling of an even-volume height-three box with at most **four** middle horizontal dominoes is connected to the parallel tiling along any even side of the base.

**Proof.** By Theorem 7 the only further case to exclude is a component minimum of four. Repeat the survival test in Lemma 6. In place of connectivity of $C$, allow exactly the following three types established in Proposition 8.

1. One connected set of eight sites.
2. A connected set of six sites and a separate edge at distance two.
3. Two connected sets of four sites at minimum distance two through five.

These are conditions on the middle sites alone. Outer partners may extend beyond the bounding rectangle, and after a move only the new relative positions matter. The four-round check at size two used in Proposition 8 depends only on Corollary 4, so there is no circular dependence. Both implementations eliminate all records in the three types within ten rounds. The programs test a larger collection of four-edge records, as detailed in Section 11. Since every record from a minimum of four would survive every round, the theorem follows. $\square$

### Reproducing the finite checks

Both implementations are standalone Rust programs using only the standard library. From `code/middle` on Windows run

~~~powershell
New-Item -ItemType Directory -Force engine/target | Out-Null
rustc -O middle.rs -o engine/target/middle.exe
.\engine\target\middle.exe
rustc -O middle_audit.rs -o engine/target/middle_audit.exe
.\engine\target\middle_audit.exe
~~~

Each run checks two edges to depth four, three edges to depth eight, four edges to depth ten and five edges to depth six. A surviving record aborts the program and prints a witness. Successful runs print one line per size. The printed counts measure work in the two enumerations. Only emptiness of the survivor sets is used.

**Partner arrays.** [middle.rs](../code/middle/middle.rs) grows connected matchings by adjoining one touching disjoint edge, taking a representative under translations and square symmetries at each level. This covers every connected matching by ordering its edges along a spanning tree of contacts. For the second type above it adds an edge at distance two through four from a connected triple. For the third type it starts with one touching pair, adds the nearer edge of the other pair at the prescribed distance, then attaches its mate. A scan of the distances between edges tests the allowed types.

For each middle site the program assigns its two outer partners, respecting matching constraints, and tests the square exclusions as soon as possible. It represents middle mates by consecutive indices. A pivot changes one indexed site, redirects its outer arm and tests the choices on the other side. Square flips on outer floors are tested when two middle sites are on one side of the square and their partners form the parallel side. This subset of the allowed flips suffices. Dropping moves makes survival easier, so elimination is conclusive.

**Edge lists.** [middle_audit.rs](../code/middle/middle_audit.rs) instead grows connected sets of single sites. It joins independently generated sets of the required sizes for the two disconnected types. For two connected pieces of $i,j$ sites with gap at most $g$, translations between their chosen origins need only range from $-(i+j-2+g)$ to $i+j-2+g$ in each coordinate. The program retains the resulting site sets in every orientation for testing successors. For initial enumeration it selects one representative of each site set up to symmetries, then tries every perfect matching on it. A symmetric set may support several equivalent matchings, which explains why the two programs need not print the same counts. It builds the outer edge lists one floor at a time and tests flips by comparing pairs of edges. Pivots replace two edges and remove outer edges no longer meeting the middle set.

Both programs encode planar sites as $x+64y$. The generated sets, offsets and neighboring sites fit within the range where horizontal differences have absolute value below 32. Indeed the longest initial displacement of two component origins is 13, to which their separate spans add at most six. Pivots are checked against the geometric restrictions at each step. Even ten steps from a retained set of diameter at most thirteen and inspection of an extra neighbor in each direction are safe. All arithmetic on sites fits in signed 16-bit integers.

## 8. A local test for a touching pair

A **pair** here means a whole cluster of two middle edges. Distances between sets are minimum Manhattan distances between their sites.

**Lemma 10.** At a positive minimum, if a pair is at distance at least four from all other middle sites, one can split it into two singletons within four rounds, keeping the remaining middle edges fixed and never approaching them closer than distance two. A round can include a preparatory slide.

**Proof.** Test just the pair by the rules of Lemma 6. In the recursion give the record immediate survival if a middle site ever comes within distance one of the shell
$$
W=\{z:\operatorname{dist}(z,C_0)=4\},
$$
where $C_0$ is the initial set of four sites. Apply this test **before** checking for a split or a square exclusion. Otherwise use precisely the two-edge test of Lemma 6. Both programs eliminate every initial pair record within four rounds with this extra escape option. This is the size-two run in Section 7. It also certifies the original, weaker assertion.

Here is why this test can be used locally. Until escape, every local middle site is at least two steps from all external middle sites. A pivot changes the set of sites by adding a neighbor of a retained site. Consequently it cannot jump across the shell. An external arm might block a pivot only when its target is adjacent to an external middle site. In that event the proposed successor is counted as an escape, so this move cannot be used to eliminate the record. In particular there is a listed choice of partner in such a case. The external middle site itself is missing from both local outer matchings, and can be listed if the target's opposite partner is unknown. When the pivot stays away, its actual opposite partner is among the choices, since omitting external arms only enlarges the choices. Square flips are completely local.

Follow the moves certifying deletion, with the actual partners revealed after each pivot. A square reduction would contradict minimality, and escape was allowed as permanent survival. The only possible outcome is a split before escape. $\square$

**A second use of the same calculation.** When the actual set $F$ of external middle sites is known, the same argument works with $F$ in place of $W$, counting any contact as immediate survival. A pair that is forbidden to split while the other edges stay fixed must pass this four-round test. A pair that fails can be discarded before assigning the outer partners of the other clusters.

## 9. Five middle edges

**Lemma 11.** There cannot be a minimum consisting of one connected triple and any positive number of singleton clusters, with no other clusters.

**Proof.** By Proposition 5 all midpoints lie in the bounding rectangle of the triple. The sum of the width and height of this rectangle is at most four. Indeed two contacts forming a spanning tree have total midpoint distance at most four, and their horizontal and vertical projections must cover the respective spans.

For each singleton the two witnesses from Proposition 5 require span at least four along the corresponding diagonal coordinate. Thus the rectangle has span sum exactly four, and that singleton is at the midpoint of its range in that coordinate. Two singletons of the same type cannot witness each other, since they have the same value of their motion coordinate. Nor can a singleton of the other type be a witness. It would have to attain one of the two extreme corners for the first coordinate, and thus have the *central* value of the other coordinate. For a rectangle of width $w$ and height $h$, these corners have offsets $\pm(w-h)/2$ in the other coordinate, so this is possible only when $w=h=2$.

If both types occur in that square, all four corners are occupied by midpoints, as each type needs its two extremes. A singleton's midpoint must have Manhattan distance at least two from any other midpoint. To see this, the displacement between two parallel edges has integer coordinates, and for perpendicular edges the nearest endpoints are even closer than the midpoints. Every point of the square except its center is at distance strictly less than two from some corner. The center is also impossible for a singleton. It differs from a corner by one in each coordinate, so the edges there would be parallel with adjacent endpoints. Hence all singletons are at corners. Singletons of opposite types would then be at neighboring corners, the forbidden geometry in Proposition 5. This proves that no singleton can serve as a witness.

Fix a singleton as in Lemma 3, spanning $s=0,1$. Both witnesses must now come from the triple. Its six connected sites have diameter at most five. They must reach $s=-2$ and $s=3$, so both witnesses occur at the very first attempted steps in the two directions. The witnessing sites must be
$$
p\in\{(-1,-1),(0,-2)\},\qquad
q\in\{(1,2),(2,1)\}.
$$
A path inside the triple from $p$ to $q$ must consist of exactly five east or north steps. From $(-1,-1)$ either first step is adjacent to the singleton. From $(0,-2)$ the path must go east twice to avoid adjacency, and then north through $(2,0)$, again impossible. $\square$

**Theorem 12.** In every height-three box of even volume, all tilings with at most five horizontal middle dominoes are connected to the parallel tiling along any even side of the base.

**Proof.** It remains to exclude a component minimum of five. Proposition 5 excludes five singletons. One pair and three singletons are impossible since the midpoint rectangle of the pair has diameter at most two, too small for the witnesses. Lemma 11 excludes a triple and two singletons. The possible cluster sizes are
$$
5,\qquad 4+1,\qquad 3+2,\qquad 2+2+1.
$$

In the last two types each pair must have another cluster at distance at most three. Otherwise Lemma 10 would split it, giving one of the excluded types. In particular, **no pair may split without making contact with the other clusters** while the other edges are fixed.

For $4+1$ the four connected edges have midpoint span at most six in either diagonal coordinate. For $2+2+1$ with pairs at distance at most three the corresponding span is at most eight, by joining the two pair trees by a link of length at most four. In both cases the nearer longitudinal witness of the singleton differs from it by at most four in its motion coordinate and by at most two transversely. Thus the singleton is within site distance four of the rest. Here we use that the minimum endpoint distance is at most the midpoint distance for grid edges. For $2+2+1$ with pairs farther apart, each pair is within three of the singleton, so the pairs are within seven of one another.

These restrictions leave finitely many initial records. Apply the same closure test as in Lemma 6 with the new geometric conditions. Both programs eliminate all candidates within six rounds after the separate pair tests described below. Every true minimum record would pass those tests and survive all six rounds. This contradiction proves the theorem. $\square$

### Details of the size-five verification

Run the commands of Section 7. The size-five runs use the following independent enumerations.

* [middle.rs](../code/middle/middle.rs) grows the connected shapes directly. For $4+1$ or two close pairs plus a singleton, grow the four nonsingleton edges first, then attach the singleton at distance two through four. For $3+2$ or two farther pairs plus a singleton, start with the triple or one pair and the singleton. Add the nearer edge of the remaining pair at distance two or three, then its mate. The midpoint test uses doubled coordinates and tries either direction for an isolated edge. After filling the outer partners of a pair, the program tests it locally against the other six sites as in Section 8, before filling the rest.
* [middle_audit.rs](../code/middle/middle_audit.rs) joins connected sets of four and six sites at gaps two or three. It also attaches a singleton to a connected eight-site set or to two four-site sets at gaps two through seven. Component origins need only be displaced by at most the sum of their diameter bounds and their gap. The first site of the singleton lies inside the site bounding rectangle of the other components by Proposition 5 and integrality. The two witnessing **sites** have longitudinal offsets of at least $5/2$ on opposite sides of the singleton midpoint and absolute transverse offsets at most $3/2$, as in the proof of Proposition 5. The audit tests this site condition before assigning matchings. It builds the records of each cluster separately, tests each pair against the external sites, then joins compatible records.

Both implementations give a pair permanent survival on contact during its preliminary test. These tests are used to discard initial records only. In the six-round recursion it is safe to keep a larger set of possible successors, because the assertion being verified is emptiness. The number of initial records printed by one implementation need not match the other.

## 10. A consequence for arbitrarily many middle dominoes

**Theorem 13.** Take any tiling realizing a positive component minimum. Select between one and five middle dominoes. There is a sequence of moves bringing a selected middle site within Manhattan distance two of an unselected middle site, with all unselected middle dominoes fixed throughout. At the end of each slide, pivot or square flip the tiling is still a minimum. At intermediate times at most one extra middle domino is needed.

**Proof.** If the distance is already at most two, take the empty sequence. Otherwise retain the selected middle matching and the outer edges incident to it. Consider all such records attainable by slides and the moves of Lemma 6 on the selected matching and its outer partners. Assume none attains distance two. Since the box is finite these records form a finite family with bounded coordinates.

All the square exclusions apply to the retained edges. Every proposed pivot has target at distance at least two from the unselected sites, since the target neighbors a selected site. Consequently no external arm can obstruct that pivot. Whenever an unobserved partner is needed, the actual partner after sliding is among those listed. Flips of two retained edges are also legal. Thus the projected family is closed under the rules of Lemma 6. A square flip in the middle simply keeps both replacement edges selected.

The arguments above exclude **any** such finite family of positive size at most five. Indeed Lemma 3 and Proposition 5 use only successive available pivots, their exclusions and bounded coordinates. Corollary 4 and Lemma 6 then exclude sizes through three. The local pair and split arguments of Sections 6–9 require only the same closure property, because at each step a successor can be chosen from the family and deleting other arms merely enlarges the list of choices away from contact. Thus sizes four and five are impossible too. This proves the claim. $\square$

## 11. Separating small groups from one another

A group of middle dominoes is **dispersed** if no two of its edges have adjacent endpoints. This concerns just the selected edges. A group can be dispersed without decreasing $m$.

**Lemma 14 (uniform dispersion).** In a tiling attaining a positive component minimum, select $k$ middle dominoes, $2\le k\le4$. If the initial distance from their sites to the remaining middle sites is at least the indicated gap, one can disperse the selected group, ending at the same minimum, with every other middle domino fixed. The table gives upper bounds on rounds and on distance from the initial selected sites. The latter applies to the selected matching after each completed move.

| $k$ | Sufficient initial gap | Rounds | Distance from initial sites |
|---:|---:|---:|---:|
| 2 | 4 | 4 | 2 |
| 3 | 5 | 12 | 3 |
| 4 | 15 | 22 | 13 |

The minimum-distance assumption is vacuous when there are no remaining edges. Intermediate slides may use one extra middle domino.

**Proof for two.** Use Lemma 10. For clarity, any site at distance three from the initial connected four sites has a neighbor at distance four. Indeed the width plus height of their site bounding rectangle is at most three. A lattice site inside that rectangle is within two of at least one initial site. Otherwise all four sites are at the maximum possible distance three, which is impossible for adjacent sites by parity. From a site outside, step farther out in a separating coordinate. Thus the shell escape in Lemma 10 prevents a displacement of three even on the final step.

**Proof for three.** Test a connected triple and also a pair with a singleton at distance two or three. A pair farther from a singleton can be split by the two-edge case. In the recursion, count possible interference from any outside site initially at distance at least five as permanent survival. More precisely, the two programs implement the following safeguards.

* [middle.rs](../code/middle/middle.rs) gives immediate survival if a new middle site reaches distance four from the initial six sites. If a pair and a singleton separate to gap at least four, the program also gives survival unless every site of the pair is within one of the initial six sites. Thus if the pair test is used it starts at distance at least four from any outside site.
* [middle_audit.rs](../code/middle/middle_audit.rs) instead places an external shell at distance five. It gives immediate survival on approaching within one of the shell and requires a remaining pair to be at least four from the shell before declaring it dispersible. The shell covers all possible interference since a path from the initial sites to any point outside must meet it. In detail, a current site at initial distance less than five that is too close to a possible external site is at least as close to some shell site along a shortest path to that external site. The audit needs the shell only in the coordinate range $[-12,12]^2$, since the initial diameter is at most seven and one initial site is the origin.

Both tests eliminate every candidate in eight rounds. In the first test a residual pair starts within one of the initial sites and needs at most four more rounds within another two steps. In the audit the pair procedure keeps the shell at distance at least two. This also keeps the whole procedure within three of the initial sites. Indeed their bounding rectangle has width plus height at most seven, by a spanning tree including the gap of at most three. A point inside it cannot have distance four or more from every initial site. Otherwise consider the corners in the closed coordinate quadrants from the point containing initial sites. Each of those corners is at distance at least four. Opposite corners have distances summing to at most seven, so the eligible corners share a side. This forces all initial sites strictly on one side of the point in the corresponding coordinate (a site tied in that coordinate qualifies for both signs), contradicting containment in the bounding rectangle. A point at distance four outside the rectangle has a neighbor in the shell. The selected edges remain at least two from the external sites. The local argument of Lemma 10 therefore applies throughout.

**Proof for four.** Within the selected set the following shapes already admit dispersion.

1. All singletons need no moves. If the only nonsingleton cluster is a pair at least four from both singletons, split the pair.
2. Two pairs at distance at least six can be split in succession. The first split stays within two of its initial sites, so the second still has gap at least four.
3. If a singleton lies at least five from the other three edges, disperse those three. They remain at least two from that singleton.

These operations take at most twelve rounds and stay within three of the starting sites. They also work if the external sites are at distance just five. For the unresolved shapes, the four-edge computations in Section 7 allow the following enlarged list.

* One connected set.
* A triple and a singleton at distance two through four.
* Two pairs at distance two through five.
* One pair and two singletons, one within three of the pair and the second within four of the union of the first six sites.

The last description is exhaustive. If the pair cannot be split immediately by item 1, one singleton is within three of it. If the second is at least five from the other three edges, item 3 applies. For this last shape, first test the pair against the two stationary singletons as in Section 8. If that test fails, the pair can be split without any contact, dispersing the group. The preliminary test is used only for initial records. It is not required of successors. The edge-list program grows the six-site set by a gap of at most three and adds the last edge by a gap of at most four. The translation ranges seven and twelve follow by summing diameters and gaps. The partner-array program uses the same distances to adjoin edges.

On this enlarged list the two implementations eliminate all remaining initial records in ten rounds. Both cache results for four-edge records only, keyed by the entire record. Survival at depth $r$ implies survival at every smaller depth. Failure at $r$ implies failure at all larger depths. The cache has no dependence on an external set in this calculation. Clearing it only costs time.

Follow the deletion choices until reaching a directly dispersible shape. In ten rounds the distance to the external sites falls by at most ten, leaving at least five. Finish by items 1–3, taking at most twelve further rounds. This gives the last line of the table. $\square$

**Theorem 15 (a density condition).** In any height-three component with positive minimum, choose a minimum tiling with the largest possible number of clusters. Subject to that, maximize the sum of the ordinary horizontal $x$-coordinates of all middle sites. Join middle dominoes whenever their minimum endpoint distance is at most fourteen. Every connected component of this graph contains at least five dominoes. In particular every middle edge has at least four others within midpoint distance sixty.

**Proof.** Suppose such a component contains at most four. If it contains a touching pair of edges, apply Lemma 14 to the component. Its external gap is at least fifteen and remains at least two. The number of clusters has increased, a contradiction.

It remains to exclude a component consisting entirely of singleton clusters, even one singleton alone. Take a rightmost midpoint in it. Suppose its edge moves along $s=x+y$ in Lemma 3. Attempt the first forward pivot. If neither forward neighbor of the target belongs to another middle edge, this pivot is possible and the edge remains isolated. It increases the sum of $x$-coordinates by one with the number of clusters unchanged. Hence a forward neighbor must be a middle site. Its edge is within site distance two, and thus is in the same component. As in Proposition 5 its midpoint cannot lie farther left, and equality forces a midpoint two steps north on the same motion axis. Apply the argument again in the original tiling. The chain cannot terminate. An edge moving along $t=x-y$ gives the descending version. This contradiction proves the component bound.

Starting at any edge in a connected graph with at least five vertices, at least five vertices are within four links, including the starting edge. Each link has midpoint distance at most fifteen. $\square$

## 12. A sufficient induction for height three

The preceding argument gives a finite test at each successive size. For a singleton set $r_1=0$. Suppose for each $i<k$ one has a local dispersion strategy for $i$ selected dominoes whenever external sites start at distance at least $r_i+2$. Require the strategy to keep all external middle dominoes fixed and stay within $r_i$ of the original selected sites, as in Lemma 14. For $k=5$ the proved radii are
$$
(r_1,r_2,r_3,r_4)=(0,2,3,13).
$$

If a partition into $i$ and $k-i$ edges has site gap at least $r_i+r_{k-i}+2$, process the two parts in turn. The first stays far enough from the second to let it disperse afterwards. Their final gap is at least two. This uses only the smaller strategies and works whenever the external sites are initially at distance at least $2+\max_{i<k}r_i$.

It remains to test undispersed records having no such partition. Join edges whose site gap is at most
$$
L_k=1+\max_{1\le i<k}(r_i+r_{k-i}).
$$
This graph must be connected, or one component and its complement give a qualifying partition. Thus the total site diameter is at most $(k-1)(L_k+1)+1$ by a spanning tree. Up to translation there are only finitely many records of this diameter, including all possible incident arms. Apply the deletion rule of Lemma 6, discarding dispersed records and those with a qualifying partition. If the list empties in $d$ rounds, perform at most $d$ rounds and then, if necessary, disperse the separated parts. Taking $r_k=d+\max_{i<k}r_i$ keeps the external sites far enough away throughout.

For a sharper enumeration, take a minimum spanning tree with the endpoint gaps as weights. Removing a tree edge gives a partition for which that edge realizes the minimum gap, since a shorter replacement would reduce the tree weight. So a tree edge splitting off $i$ vertices has weight at most $1+r_i+r_{k-i}$.

At five, each single edge must be within fourteen of the remaining edges and every two-edge subset within six of its complement. These are distances to the other **selected** edges. On any tree path at most two links can split off a single vertex. The other links have weight at most six. A path uses at most four links and five dominoes, so the site diameter is at most $2\cdot14+2\cdot6+5=45$. This gives a $46\times46$ bounding square for the selected sites, with outer partners allowed beyond it. These restrictions are deliberately weaker than the global minimum restrictions in Theorem 12, since the calculation must work even in the presence of distant external edges.

If these lists always empty, applying dispersion to the entire middle matching contradicts Proposition 5 whenever the component minimum is positive. Theorem 7 then gives connectivity at height three. A nonempty residual list need not be realizable in a box, since the exterior partners in different rounds might be incompatible or a sequence could drift by translation.

## 13. Uniform dispersion of five edges

The finite test at five in Section 12 can be bypassed. We reuse the already checked **global** five-edge calculation from Section 9, with a way to handle records that fail its geometric tests far from the boundary of the full matching.

**Theorem 16.** In a height-three tiling attaining a positive component minimum, select five middle edges at site distance at least 44 from the unselected ones. They can be dispersed within 64 rounds, with the remaining middle edges fixed. Every selected site stays within 42 of the initial selected sites after each round. Thus $r_5=42$ is sufficient.

### 13.1. A way out when a geometric condition fails

For now treat only the five selected edges. Isolation, pairs, and clusters are relative to this selection. To justify the local arguments we allow an initial stage of at most ten rounds, followed, if needed, by a walk of at most 32 pivots. At the start of any of these at most 42 rounds the gap to the unselected edges is at least three. Indeed a pivot adds a neighbor of a retained site. No unselected arm can therefore block the target of a pivot. The square exclusions hold on the selection, and omitting unselected arms only adds possible opposite partners.

Given an isolated edge and a choice of one of its two directions from Lemma 3, draw the infinite sequence of positions its walk would take in the lattice. The other four selected edges are stationary in this construction. Call the direction blocked if at some step one of the two forward neighbors of the target is a site of one of those four. This is a geometric test, independent of the box walls. If a direction is unblocked, the walk is available for as many steps as the separation budget allows. At each step the existing transverse arm ensures the target belongs to the rectangle. The forward-neighbor test preserves isolation, and the square exclusions force the directions for the next step.

We use two observations.

1. If every isolated edge is blocked in both directions, each has exactly the witness inequalities of Proposition 5, using the first obstructing sites. The extreme-midpoint argument and the geometric proof of Lemma 11 then apply entirely to the selection.
2. Suppose some midpoint lies outside the bounding rectangle of the nonsingleton midpoints. If all five are isolated we are done. Otherwise reflect or interchange axes so the rightmost midpoint line lies strictly to the right of that rectangle. Every edge there is isolated. Start an eastward diagonal walk on that line. If it is blocked, its witness has to lie on the same line, by the equality argument in Proposition 5. It is another singleton of the same type, two steps north or two steps south according to that type. Continue looking for witnesses in the original record, without performing any moves. Finiteness gives an unblocked eastward walk from some rightmost edge. Each step increases its midpoint's $x$-coordinate by $1/2$. After 32 steps it is at midpoint distance at least 16 from each of the other four, hence at site distance at least 15. Each endpoint is half a unit from its midpoint.

For the complementary case suppose all midpoints are inside the rectangle of the nonsingletons. We may assume each pair has another selected edge within site distance three. If a pair lacks one, split it by Lemma 10 in at most four rounds. This leaves either a triple and two singletons, a pair and three singletons, or five singletons, so another such split is unnecessary. Recheck the rectangle after the split.

The sum of the spans of this rectangle is at most twelve. If a split leaves just one pair, its rectangle has span sum at most two, even if this remaining pair is far from all the singletons. For a connected cluster of $j$ edges alone the bound is $2(j-1)$, by a spanning tree. For a triple and pair the connecting link costs at most four more midpoint units. For two pairs and a singleton, the pairs either have gap at most three or both have gap at most three to the singleton. In the latter case join the pairs through the singleton, for a total bound $2+4+4+2=12$. These bounds also cover the configurations after a split.

Consequently any unblocked walk in this rectangle case reaches site distance at least 15 from the other four within 28 steps. The initial spread along its motion coordinate is at most twelve and the leading midpoint advances by one unit per step. At the end the longitudinal difference is at least sixteen.

### 13.2. Using the six-round calculation

Start with an undispersed selection. If it fails the rectangle test, use observation 2. If a pair lacks a neighbor within three, split it as above. If a direction is unblocked in the remaining rectangle case, use the 28-step walk. Otherwise the witness conditions apply. In particular a lone pair or a lone triple accompanied only by singletons is impossible by the span argument and Lemma 11. The remaining possibilities are precisely among the initial geometries enumerated in Section 9.

If a pair fails its preliminary four-round test against the other selected sites, follow that deletion strategy. It must split without touching those sites. The result now has either a triple or a pair as its only nonsingleton cluster. It must admit one of the walks above, since otherwise the witness conditions contradict this geometry.

In the remaining case the size-five verification of Theorem 12 supplies at most six rounds of moves. Follow deletion choices with the actual opposite partners revealed at each step. The recursion tests the square exclusions and necessary geometry again on successors. It may keep extra records, since it does not repeat the preliminary pair tests. No actual local successor can fail a square exclusion at a component minimum while the external gap is at least two. Hence at or before round six we have a dispersed group or a failure of the required geometry. Apply the preceding geometric argument there. More explicitly, a record with all directions blocked and every pair near another selected cluster passes the necessary geometry tests in both programs, by the derivation in Section 9. Their contrapositive supplies an unblocked direction or a pair to split. The preliminary pair test, if used, already leads to an excluded geometry, so there is at most **one** four-round split in addition to the six rounds.

The initial work thus costs at most ten rounds. If a walk is needed, hold the other four selected edges fixed while walking. After at most 32 further rounds the walking edge has gap at least 15 to the four. Those four have moved by at most ten steps from their original set, so they are still at distance at least 34 from every unselected site. Apply Lemma 14 to the four, with the walking edge now also held fixed. Its 22 rounds disperse them and leave distance at least two from the walking edge. The four stay within $10+13=23$ of their original set, and the walking edge stays within $10+32=42$ of the original five. This proves Theorem 16. $\square$

**Corollary 17.** For the extremal minimum tiling in Theorem 15, joining middle edges at site distance at most 43 gives components of at least six edges. Indeed a smaller component with a contact could be dispersed by Lemma 14 or Theorem 16, increasing the number of clusters. For a component made up of isolated edges the rightmost-line argument of Theorem 15 applies unchanged.

## 14. From global tests to local strategies

The link between the two types of calculation works beyond five, even without a numerical bound on the length of an escaping walk.

**Proposition 18.** Assume the smaller dispersion strategies of Section 12 for some $k\ge2$. If its finite deletion test at $k$ leaves a nonempty residual list, there exists a nonempty family of undispersed $k$-edge records, closed under the moves of Lemma 6 **up to translation**, with bounded site diameter. In every record in this family the witness conditions of Proposition 5 hold. In particular the test can be strengthened by deleting records that fail those conditions, without changing whether a nonempty closed family exists.

**Proof.** Use the final list itself, including all translates of its records. At each step of the walk on an isolated edge, choose a listed successor and place it in the actual coordinates of the move. The other $k-1$ edges remain fixed. An unblocked walk would send the moving edge arbitrarily far from any one of them, contradicting the uniform diameter bound. This works even if a sequence of moves could translate the entire group. Thus every walk has a first obstruction. Proposition 5 now applies. Removing records that cannot lie in any residual family cannot destroy such a family. $\square$

More generally a contradiction for **bounded-diameter** closed families at size $k$ suffices for the uniform dispersion step at $k$. The absolute location of the records need never be bounded. Conversely a residual list by itself does not certify a counterexample in a real box.

## 15. A bound for six edges

**Proposition 19.** In a height-three component with minimum six, the twelve middle sites in any minimum tiling have diameter at most 22. The same bound applies to the residual list at size six in Section 12.

**Proof.** We give the proof for both settings. For a residual family we use Proposition 18 and choose successors inside that family. The two- and three-edge procedures of Lemma 14 are available on sufficiently separated subsets, since those procedures use only the partner choices and local moves. In the family setting a square exclusion is forbidden, and an actual minimum has the same property.

No record can consist of singletons alone, or one pair or triple together with only singletons, by Proposition 5, the span bound for a pair, and Lemma 11. In particular **every partition into two threes has site gap at most four**. Otherwise disperse one three by Lemma 14, leaving at most one triple or one pair in the other three and no contacts between the parts.

For a cluster of $j$ edges, the sum of the midpoint spans is at most $2(j-1)$. A link between clusters of gap $g$ adds at most $g+1$ to a spanning tree on their midpoints. Once the nonsingleton midpoints are bounded, Proposition 5 includes the singleton midpoints in their rectangle. Adding one to the span sum bounds the site diameter.

* With just one nonsingleton cluster the diameter is at most eleven.
* For $4+2$, if the gap is at most three the diameter is at most $7+3+3=13$. Otherwise split the pair. The result has a single nonsingleton cluster of size four, hence diameter at most seven. During each round the site sets before and after are within one of each other in both directions. Only the pair moved, so its original sites are within four of the final ones. The original diameter is at most eleven in this case.
* For $3+3$ the gap bound for two threes gives diameter at most $5+4+5=14$.
* For $3+2+1$ the pair must be within three of another cluster. Otherwise splitting it leaves only the triple and singletons. The triple is within four of the remaining three. Thus the gap between the triple and pair is at most eight, allowing a route through the singleton. The site diameter is at most $4+9+2+1=16$.
* For $2+2+1+1$ each pair must likewise be within three of another cluster. If the pairs are farther than three from each other, choose a nearby singleton for each. A common choice gives pair gap at most seven. For distinct choices, group each pair with its chosen singleton. The two threes have gap at most four, giving pair gap at most $3+1+4+1+3=12$. Therefore the site diameter is at most $2+13+2+1=18$.
* For $2+2+2$, if each pair has a neighbor within three then the three pairs are connected by two such links. The diameter is at most $3+3+3+3+3=15$. Otherwise split a distant pair. The previous case gives diameter at most eighteen afterwards. The other two pairs have not moved and the original moving pair itself has diameter at most three. Thus the original diameter is at most $18+4=22$.

This exhausts the cluster types and proves the bound. $\square$

The six-edge test can therefore restrict the middle sites to a $23\times23$ square up to translation, allowing arms outside that square and re-centering successors. Its records must also satisfy the two-threes gap test.

## 16. A width bound using only half-size groups

**Theorem 20.** Take a minimum with $k\ge2$ middle edges, or any record in a bounded-diameter closed family of $k$-edge records as in Proposition 18. Let $r_i$ be the dispersion radii available for groups of size $i$, with $r_1=0$. Consider a coordinate cut separating $i$ edges on the left from $k-i$ on the right, with no edge straddling the cut. The difference between the first occupied column on the right and the last occupied column on the left is at most
$$
1+r_{\min(i,k-i)}
$$
whenever this radius has been proved. The same holds for rows. Here occupation is by middle sites only.

**Proof.** Call the smaller part $A$ and the other part $B$, breaking a tie either way. If the difference were at least $r_{|A|}+2$, disperse $A$ while keeping $B$ fixed. The required site gap follows from the projected gap. Every resulting site of $A$ is on the original side of every site of $B$, with at least two units of separation in that coordinate. Thus all edges in $A$ are now isolated and all nonisolated midpoints belong to $B$. This violates Proposition 5. If $|A|=1$ no move is needed.

In a bounded-diameter closed family the same proof uses the local dispersion procedures. For clarity, keep the full record during the procedure. A pivot in the smaller part that remains at distance at least two from the other part cannot encounter an arm of the latter at its target. The full record supplies at least one successor, and its restriction is among the smaller procedure's choices. A pivot counted as a possible contact in a preliminary test cannot be the move certifying deletion. These are the projection arguments of Sections 8 and 10. They apply recursively to Lemma 14 and Theorem 16, including each diagonal step. If the full family is kept up to translation, use translated representatives that leave $B$ fixed. At the end Proposition 18 supplies the same extreme-midpoint contradiction. $\square$

**Corollary 21.** With radii available through $\lfloor k/2\rfloor$, put
$$
G_k=\sum_{i=1}^{k-1}(1+r_{\min(i,k-i)}).
$$
If $h$ of the middle dominoes point along the $x$-axis, all middle sites fit in a rectangle with at most
$$
(1+h+G_k)\ \text{columns and}\ (1+k-h+G_k)\ \text{rows}.
$$

**Proof.** Project the dominoes to closed intervals on the $x$-axis. Their union has total length at most $h$. The gaps in the union correspond to distinct values of $i$ in Theorem 20, since each intervening component contains another interval, possibly a point. Their lengths sum to at most $G_k$. Add one to the span to count columns. Exchange the axes for rows. $\square$

For six, the five gap bounds are $1,3,4,3,1$. The two dimensions are at most $13+h$ and $19-h$. In particular a $19\times19$ square suffices, and both dimensions cannot simultaneously exceed sixteen. The diameter and partition restrictions of Proposition 19 still apply. More generally the established radii
$$
(r_1,r_2,r_3,r_4,r_5)=(0,2,3,13,42)
$$
bound the search for a positive minimum at every size up to eleven without assuming the intervening cases are solved. The individual gap bounds remain necessary even at larger sizes.

### What a finite check would establish

At a given size one may enumerate only normalized middle matchings satisfying the width and gap bounds, include **all** incident outer arms, then use the square exclusions and deletion test. A new record is normalized afresh. Reaching outside the original rectangle of coordinates before normalization is not a rejection. Theorem 20 shows that these filters retain every bounded-diameter closed family at that size. Thus emptiness rules out a component minimum of that size. With all smaller dispersion strategies available, emptiness also proves the next dispersion step by Proposition 18. A nonempty list is a result about the projected rules alone.

## 17. One-sided cuts

We can improve the rectangular bound because a separating line puts the entire exterior on one side. The result below holds for any number of middle dominoes, both at a positive minimum and in a bounded-diameter closed family.

**Theorem 22.** Separate the middle matching by a vertical line, with two or three edges on its left and at least one on its right. No middle edge crosses the line. Let $H$ be the rightmost occupied column on the left and $J$ the leftmost occupied column on the right. If $J-H\ge2$, then $J-H=2$ and **all the left sites are in column $H$**. The assertion holds after reflections and exchange of axes.

**Proof.** Hold the right edges fixed. While all left sites have $x\le J-2$, they are nonadjacent to the right sites. At least two left edges must touch. Otherwise the extreme left midpoint violates Proposition 5.

For any isolated left edge, consider the diagonal walk of Lemma 3 in the direction of decreasing $x$. Each pivot adds a site exactly one column left of the removed site. Neither forward neighbor of the target lies farther right than the current rightmost site of the moving edge. Thus the obstruction must come from the left group. Without it, one edge could move indefinitely with all others fixed, contradicting finiteness or bounded diameter.

It suffices to test a connected pair, a connected triple, and a pair with a singleton at distance two. If the singleton starts farther away, walk it left until just before the first obstruction, when it is at distance two from the pair. If the theorem holds there, all three edges must now lie in column $J-2$. Yet at least one move was made and its last step introduced a site strictly left of $J-2$. This excludes the farther starting positions.

**Finite check.** Use the records of Section 4 for the left group alone. Fix a threshold $L$ with $H+2\le L\le J$. Give permanent survival as soon as any site reaches $x\ge L-1$, before testing any exclusions. Until then the square exclusions apply. A pivot target obstructed by a right arm must have a right neighbor in the exterior, so is in the escape zone. The external site is absent from both local outer matchings and supplies a listed option when the opposite partner is unknown. Thus no move certifying deletion depends on an assumed state of the right group.

Reject a record without a touching pair or with a singleton that lacks a leftward obstruction. Otherwise test survival recursively under the local moves. For each initial record choose

$$
L=\begin{cases}
H+3&\text{if all its sites have the same }x,\\
H+2&\text{otherwise.}
\end{cases}
$$

In a violation of the theorem $L\le J$. Both implementations eliminate every such initial record within seven rounds. $\square$

### Reproduction

The commands of Section 7 include these tests. The initial lists include distance three as well as distance two. Successors need not belong to the initial lists. The threshold stays in the original coordinate frame.

* The partner-array implementation tests four signed normals on its symmetry representatives. The function **separated** tests a necessary inequality for a blocking site. In coordinates with $x$ increasing toward the exterior, let $(-1,b)$ with $b\in\{-1,1\}$ be the direction of motion. If $(u,v)$ is twice the displacement from the moving midpoint to a blocking site, the calculation in Proposition 5 gives $-u+bv\ge5$ and $|u+bv|\le3$. The variable **sign** equals $-b$.
* The edge-list implementation uses every orientation of the site sets and a fixed cut normal. The function **cut_survives** follows the two alternating directions of the leftward walk explicitly. It checks both forward neighbors of each target, stopping when the leading site lies left of every original site. At that point a blocker is impossible.

The initial site span is at most seven and seven rounds increase it by at most seven. Doubled horizontal differences therefore fit the signed coordinate range of the site encoding. The explicit walk moves left once in every two steps, so it stops before any horizontal wraparound.

**Corollary 23.** For $k\le7$, any positive minimum of size $k$ fits in a $2k\times2k$ square of middle sites. The same bound holds for a bounded-diameter closed family at that size, with translation of each record permitted. In particular **a six-edge test needs only a $12\times12$ square** for the twelve middle sites, with outer partners allowed beyond the square.

**Proof.** If a column between occupied columns is empty, the smaller side of the gap has at most three edges. A single edge is excluded by Theorem 20. By Theorem 22 the gap has just one empty column, and on the smaller side all sites lie in one extreme column containing at least four sites. Charge the empty column to that extreme column. Any one extreme column can receive at most one charge, since it must be the only occupied column on its side. The occupied columns and their charges therefore number at most the $2k$ sites. Apply the argument to rows. $\square$

If a dimension has an internal empty column, its width is in fact at most $2k-2$, since the charged column and the empty column use at least four sites together. The physical box can be much larger than this bound on its middle matching.

## 18. An extremal test and the six-edge case

For a set $C$ of $n$ middle sites put
$$
E(C)=\sum_{\{p,q\}\subset C}\|p-q\|_2^2
    =n\sum_{p\in C}\|p\|_2^2-\left\|\sum_{p\in C}p\right\|_2^2 .
$$
We call this the spread. Distances elsewhere in this paper remain Manhattan distances. Spread is translation invariant, so it attains a maximum even in a nonempty family with bounded diameter and arbitrary translates.

**Lemma 24 (spread test).** Consider a putative bounded-diameter closed family of records of any fixed size. At a record of maximal spread, test survival for any number of rounds as in Lemma 6, rejecting every successor whose spread exceeds the **initial** one. The record must survive. The test remains necessary if only a union of whole clusters is assigned outer arms, the other middle edges are kept stationary, and contact with them gives immediate survival.

**Proof.** At each move choose a successor in the family. Each such successor respects the original bound, including after any intermediate decrease. For the partial test use the projection argument of Section 8. While there is no contact, the omitted sites and their arms cannot affect a tested square exclusion. If an omitted arm obstructs a proposed pivot, the new site would be adjacent to an omitted middle site. This gives an escape, with that omitted site available as a listed partner if a choice is needed. Otherwise project the actual successor, computing spread on all the sites. This proves the claim by induction on the depth. $\square$

There is a useful one-step consequence at every size. Write $\mu$ for the centroid of $C$. A pivot replacing $u$ by $u+d$ has $d=(\pm1,\pm1)$ and changes spread by
$$
2n\langle u-\mu,d\rangle+2(n-1).
$$
Thus at a maximum every available pivot must have $\langle u-\mu,d\rangle\le -(n-1)/n$. For an isolated edge the two proposed diagonal steps remove opposite endpoints and have opposite displacement vectors. The sum of their proposed changes is $2n-4$, since the difference of the endpoints has dot product one with the forward displacement. For $n>2$ at least one step must already be obstructed **at its first target**. That target is outside $C$, so on the pivot floor it must carry a recorded arm from one of the two forward neighbors. This gives a constraint on the outer matching as well as on the middle sites.

**Lemma 25 (finite check).** Take six middle edges with outer arms as in Section 4. Assume the square exclusions, and impose the following initial conditions.

1. There are at most two isolated edges. The sites of each lie in the site rectangle of the nonsingleton clusters. Each has both directional witnesses of Proposition 5, with the blocking-site inequalities of Section 17 along its motion diagonal.
2. Each projection has span at most eleven and satisfies the gap conditions of Theorems 20 and 22 for sides containing one, two or three edges.

Within seven rounds one can force a square exclusion, an impossible partner choice, a failure of condition 1, or an increase in spread of at least **64** from its initial value. This is a statement about the projected rules, allowing all the choices of Lemma 6.

**Verification.** The two independent calculations described below allow different supersets of the records in condition 1. Every reason the programs use to reject a successor is among the outcomes in the lemma. The spread comparison always uses the original twelve sites as the reference. There are eight possible cluster partitions,
$$
6,\quad 5+1,\quad 4+2,\quad 3+3,\quad
4+1+1,\quad 3+2+1,\quad 2+2+1+1,\quad 2+2+2 .
$$

On a disconnected shape, first test each cluster alone for up to three rounds, using the full twelve sites in the geometric tests. As in Lemma 24 a proposed contact gives permanent survival **before** testing the successor. A deletion at this stage therefore already gives a strategy on the whole group. Join all remaining compatible arm assignments and test the entire record. For a connected shape go directly to this last test. Depths one, three and seven are tried in order, always restarting at the initial record. The depths are not added. Both programs eliminate every candidate. $\square$

### Reproduction

From `code/middle`, which contains the four Rust sources, run

~~~powershell
New-Item -ItemType Directory -Force engine/target | Out-Null
rustc --edition=2021 -O -C overflow-checks=yes six.rs -o engine/target/six.exe
.\engine\target\six.exe
rustc --edition=2021 -O -C overflow-checks=yes six_audit.rs -o engine/target/six_audit.exe
.\engine\target\six_audit.exe
~~~

Each program prints a verification line for each partition and aborts on a survivor. The counts are diagnostics for different enumerations. The conclusion used here is emptiness.

* [six.rs](../code/middle/six.rs) uses the partner arrays and moves of [middle.rs](../code/middle/middle.rs). It grows each connected matching one edge at a time. For the first cluster take symmetry representatives. For each later cluster try every orientation and all translations keeping both spans at most eleven. Singletons are attached last, inside the existing rectangle. A bit mask of occupied coordinates permits a missing line only next to an extreme line carrying at least four sites. This follows by applying Theorems 20 and 22 to the smaller side. For each singleton the program tries either diagonal and uses the necessary blocking-site inequalities in both directions. Spread is computed by the second formula above.
* [six_audit.rs](../code/middle/six_audit.rs) uses the independently implemented site sets and edge lists of [middle_audit.rs](../code/middle/middle_audit.rs). It grows connected polyominoes, placing the first up to symmetry and all others in every orientation. Each origin is a site, so offsets in $[-11,11]^2$ suffice. When only singletons remain, a coordinate missing strictly between the two lines next to the extremes must be supplied by a remaining site. The final projection test sorts all twelve coordinates and inspects the smaller side of each gap. The audit assigns the middle matching and then the two outer floors, and checks the site rectangle in place of the diagonal witness test. It sums squared distances directly over unordered pairs.

In both enumerations a singleton's two sites are in the site rectangle of the nonsingletons by Proposition 5. Indeed each midpoint coordinate is integral or half-integral and the bounds are integers. The site encoding of Section 7 is safe. In the audit, before rejecting an offset the largest possible horizontal difference between two added clusters is at most $22+3+3$ when there are three nonsingleton clusters. With two the corresponding bound is $11+10$. Attached singletons can extend a tentative interval by at most one each. Retained sets have span at most eleven, and the seven rounds plus inspection of neighboring sites stay below 32. The spread calculation uses signed 32-bit integers.

**Theorem 26.** In every height-three box of even volume, every tiling with at most **six** horizontal middle dominoes is connected by flips and trits to the parallel tiling along any even side of the base. There is also no bounded-diameter closed family at size six.

**Proof.** A minimum of six gives such a family by Lemma 6's projection argument. In any such family Proposition 18 supplies the witness conditions. Three or more isolated edges would leave at most a single pair or triple as the only nonsingleton cluster, excluded by Proposition 5, the pair span bound and Lemma 11. The projection conditions follow from Section 17. At a record of maximal spread, Lemma 25 contradicts Lemma 24. This excludes six. Theorem 12 excludes smaller positive minima and the zero case is handled in Theorem 7. $\square$

Theorem 13 now holds for any selection of up to six edges by the same projection argument. In particular, the six-edge result constrains positive minima of unbounded size.

## 19. A quantitative local consequence

**Theorem 27.** In a minimum tiling of a height-three box, select six middle edges at site distance at least **272** from all unselected middle edges. They can be dispersed in at most **600 rounds**, keeping every unselected middle edge fixed. After each round every selected site is within **270** of the initial selection. Thus $r_6=270$ suffices in Section 12.

**Proof.** We give the procedure on the selection and check the external distance budget below. A round is a square flip or a pivot including any preparatory slide. Once all six are isolated we stop.

### 19.1. Increasing the spread

While the initial conditions of Lemma 25 hold, run the strategy in that lemma. A square exclusion or a missing partner is impossible at a true minimum with adequate external separation. Stop this stage if an initial condition fails. Otherwise the spread has increased by at least 64 in at most seven rounds and we can start again. We can check the conditions between moves as well.

The spread of every starting record in this stage is at most $3432$. To see this, sort the twelve coordinates in one projection. Each internal gap of size two has an extreme coordinate of multiplicity at least four on one side, by condition 2. Replace two copies of that extreme coordinate $a$ by $a-1,a+1$. This increases the projected spread, since the sum is unchanged and the sum of squares increases. Each extreme is used at most once. After filling the gaps this way the sorted list has successive differences at most one. Hence its spread is at most
$$
\sum_{1\le i<j\le12}(j-i)^2=\frac{12^2(12^2-1)}{12}=1716 .
$$
Add the two projections. As $54\cdot64>3432$, a failure of an initial condition or dispersion occurs within $54\cdot7=378$ rounds.

The motion is much smaller than this round count suggests. In a pivot one site moves by a diagonal vector, so the centroid moves by Manhattan distance $2/12$. A square flip leaves it fixed. At the start of each application of Lemma 25 the diameter is at most 22. The centroid is within 22 of every current site, and the original centroid was within 22 of every original site. At most $53\cdot7$ earlier rounds have occurred. Thus the distance to the original selection during this stage is bounded by
$$
22+53\cdot7/6+22+7<113.
$$
Here the last seven use the fact that each new site neighbors a retained site. If this stage never starts, the displacement is zero.

### 19.2. When an initial condition fails

First suppose that in some projection a gap separates a smaller side of $i\le3$ edges by at least $r_i+2$, with $(r_1,r_2,r_3)=(0,2,3)$. Disperse that side by Lemma 14 in at most twelve rounds, doing nothing for one edge. Its sites remain at least two coordinate units from the other side. Unless finished, all the midpoints on the outermost line of that side are isolated. The extreme-line argument in Section 13.1 gives one with an unblocked outward diagonal walk. Walk it 90 steps, increasing its outward midpoint coordinate by 45. It now has site gap at least 44 to the other five.

Otherwise the projected gaps obey the bounds of Theorem 20 for six. The interval count of Corollary 21 gives a sum of coordinate spans at most $6+2(1+3+4+3+1)=30$, so the site diameter is at most 30.

If condition 1 fails, some isolated edge has an unblocked direction. Indeed, if all directions were blocked, the arguments of Proposition 5 and Lemma 11 applied to the selection would give condition 1. The walk can be taken for 75 steps. Its longitudinal midpoint coordinate advances by one per step, so its final separation from every other midpoint is at least $75-30=45$ in that coordinate.

It remains to treat a failure of condition 2 when the gaps obey the coarser bounds. By the counting argument of Corollary 23 some gap must violate Theorem 22, since otherwise both spans would be at most eleven. Reflect and exchange axes so that two or three edges are on the left, at projected gap at least two. We show that within 37 rounds some isolated edge has an unblocked direction.

* If all left edges are isolated, use the extreme-line argument immediately.
* For a left pair and a left singleton farther than two from it, attempt the singleton's leftward walk. A right site cannot obstruct it, as in Theorem 22. If blocked, walk up to the position just before the first obstruction. This takes at most 30 steps, since the blocking site is farther along the motion coordinate than the final moving midpoint, and the initial span in that coordinate is at most 30. The singleton is now at distance two from the pair. The last pivot added a site strictly left of the original rightmost left column, so the exceptional alignment in Theorem 22 is still impossible.
* For a connected pair, a connected triple, or the pair and singleton at distance two, use the seven-round deletion strategy of Theorem 22. Its threshold is at most the first right column. An escape counts as permanent survival, so the deleting moves keep the left group nonadjacent to the right group. At a minimum the only possible failures are loss of all left contacts or a singleton without a leftward obstruction. The former gives an unblocked walk by the extreme-line argument. In the latter case the right group cannot supply the missing obstruction.

The site diameter is now at most $30+37=67$, since it grows by at most one per round. An unblocked walk of 112 steps therefore attains midpoint separation at least 45. In all cases the walking edge is isolated and is now at site gap at least 44 from the remaining five. Hold it fixed and disperse those five by Theorem 16.

### 19.3. Checking the budget

The total number of rounds is at most
$$
378+\max(12+90,75,37+112)+64=591.
$$
Before the final five-edge procedure every site stays within $113+37+112=262$ of the initial selection. For the five stationary edges at the end of the walk the bound is $113+37=150$, to which Theorem 16 adds at most 42. These estimates also apply to every prefix of the procedure. Thus the initial external gap of 272 keeps the unselected sites more than two away, including before every proposed pivot. In invoking the smaller dispersion procedures the gap to the unselected sites is at least $272-150$ at their start. The walking edge supplies the required gap of 44 for the last procedure. This validates the local projections throughout and proves the theorem. $\square$

**Corollary 28.** In the extremal tiling of Theorem 15, join middle edges at site distance at most 271. Each resulting component has at least **seven** edges. A smaller component with a contact could be dispersed by Lemma 14 or Theorems 16 and 27, increasing the number of clusters. For a component of isolated edges the argument of Theorem 15 applies. Also, the projection bounds of Section 16 now give finite search regions for every size through thirteen, using only the proved radii through six.

## 20. A cut in taller boxes

Here we keep the entire interface above floor two fixed. For $N\ge4$ let $F$ consist of the sites occupied by dominoes from floor two to floor three. For $N=3$ set $F=\varnothing$. Write $R$ for the smallest axis-aligned site rectangle containing $F$, with distance to the empty rectangle taken as infinite. As in Section 1, $M$ denotes the horizontal edges of floor one.

If $C=V(M)$ misses $F$, each column of $F$ has a vertical domino between floors zero and one. The remaining three-floor region is exactly
$$
(D\setminus F)\times[0,3).
$$
All outer arms of $C$ avoid $F$. The only use of rectangularity in a pivot is to supply the fourth corner. The first three corners form two existing perpendicular edges, so the fourth is in $D$. It suffices to check that it misses $F$.

**Lemma 29 (erasing isolated edges).** If the middle edges are all isolated and every middle site is outside $R$, one can reach $M=\varnothing$ without changing the interface above floor two.

**Proof.** At any square exclusion of Section 2 carry out the reduction immediately. In each case the surviving middle sites form a subset of the previous sites. In particular the pivot in exclusion 3 is followed by cancellation of the new edge, and its target is an endpoint of an existing outer arm. Thus these reductions need no missing corner in $F$.

Otherwise the isolated arm patterns of Lemma 3 hold. For $M\ne\varnothing$, some midpoint is strictly beyond a side of $R$. Indeed an endpoint beyond an integral bound puts its midpoint at least half a unit beyond that bound. Choose axes so the extreme line is the rightmost midpoint line. If $R$ is empty use any rightward direction. The argument of Proposition 5 gives an unblocked rightward walk from this line. If every such walk had a first blocking site, the witnesses would form a strictly ascending or strictly descending chain of isolated midpoints on the line. Opposite types cannot witness one another there.

Each rightward step adds a site one column to the right of the removed site, beyond $R$. The walk keeps the other edges fixed and preserves isolation. Unless a square reduction becomes available, it continues with the same motion diagonal by Lemma 3. This would leave the finite rectangle. Hence a reduction occurs, and we repeat with fewer edges. $\square$

**Theorem 30 (separated groups at any height).** Let $N\ge3$. Partition $M$ into groups of sizes at most six, with no restriction on the number of groups. Use minimum Manhattan distances between sites and the following allowances.

| Group size $i$ | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|
| $b_i$ | 0 | 3 | 7 | 21 | 64 | 335 |

Require each group of size $i$ to have distance at least $b_i+1$ from $R$, and groups of sizes $i,j$ to be at distance at least $b_i+b_j+2$ from one another. Then a cut at height two is reachable by moves confined to floors zero, one and two. The base may have odd area.

**Proof.** We use the following feature of the dispersion proofs. On a group of size $i$, with other middle sites at distance at least $r_i+2$, run the procedure of Lemma 14 or Theorems 16 and 27. In an arbitrary tiling, stop at the **first** square exclusion on the group and perform the reduction. Up to that point the proofs work without minimality. More explicitly, each deletion strategy chooses a move and reads the actual partner in the successor. The partner is available by the slide argument. An escape allowed as permanent survival cannot be a move witnessing deletion. The geometric parts use the isolated arm rule, which requires only absence of the square exclusions, and the same smaller procedures. Thus every prefix through records satisfying the exclusions obeys the proved radius bound. The alternative to reaching dispersion is an earlier reduction. This argument also works in the punctured region provided the required targets avoid $F$.

The extra one in
$$
b_1=0,\qquad b_i=b_{i-1}+r_i+1\quad(2\le i\le6)
$$
allows the last move into a record failing an exclusion. A new middle site neighbors a retained site. Hence even on this step the displacement from the starting group is at most $r_i+1$, and the reduction itself only removes sites. Every target is outside $R$ if the starting distance was at least $b_i+1$. The other groups are still nonadjacent, so their middle edges are unchanged.

Process one group at a time. After a reduction from size $i$ restart on its $i-1$ remaining edges. The recurrence reserves $b_{i-1}$ more units of displacement. Stop processing a group as soon as it is dispersed. Throughout, a group initially of size $i$ has moved at most $b_i$ from its original sites. More precisely, when its current size is $h$ at a restart, the used allowance is at most $b_i-b_h$. Even after allowing every other group its full displacement, the gap to it is therefore at least $b_h+2$, sufficient for the next procedure. The analogous distance to $R$ is at least $b_h+1$. This verifies the separation assumptions inductively.

All remaining edges are now isolated and outside $R$. Apply Lemma 29. With $M$ empty, remove every remaining horizontal domino on floor zero by the two flips of Section 1. Every site of floor zero is then matched to floor one, giving the claimed cut. $\square$

**Corollary 31 (a narrow margin for up to three edges).** With $1\le m=|M|\le3$, suppose a signed coordinate $x$ satisfies
$$
\max_{u\in C}x(u)+m\le\min_{v\in F}x(v).
$$
Then the same cut is reachable. The condition is vacuous for empty $F$.

**Proof.** Induct on $m$. A single edge or an entirely isolated matching is covered by Lemma 29. Write $H=\max_{u\in C}x(u)$ and assume a contact. For a pair and a distant singleton use the leftward walk of Theorem 22 until a reduction or distance two. The walk cannot increase $H$. If there is no obstruction, finiteness forces a reduction. After any reduction the required margin for the smaller size holds.

For a connected pair or triple, or a pair and singleton at distance two, use the one-sided deletion strategy of Theorem 22. Its threshold $L$ is at most $H+3$. Every deleting move stays in $x\le L-2\le H+1$. In particular a proposed pivot into the escape zone cannot certify deletion even if its target is missing. When an opposite partner is required, the neighbor one step farther right lies beyond both recorded outer matchings and gives a listed escape. Thus all required targets avoid $F$. If all contacts disappear, apply Lemma 29. A singleton without a leftward obstruction can be walked left until a reduction, again without increasing the upper bound $H+1$. In every reduction at least one edge disappears, so the loss of at most one unit of margin is permitted by induction. $\square$

The same results apply from the other end by reflection. With an even-area base one can alternatively install a perfect matching on the cleared bottom floor to obtain a cut at height one.

**Status.** The proof excludes positive minima through six at height three. The spread test works at every size, but the seven-round increase in Lemma 25 is proved only at six. Theorem 30 handles arbitrarily many sufficiently separated groups at any height. A general proof still needs to handle dense matchings and interactions with the fixed interface when the separation conditions fail.
