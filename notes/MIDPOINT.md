# Midpoint conflicts in domino tilings of boxes

## Results

Choose **any even side** of the box as the vertical direction. Write the box as $D\times\{0,\ldots,2h-1\}$, with $D$ a rectangle of grid sites. A horizontal domino is parallel to $D$. In the two floors next to the midpoint let $P,Q$ be the projected horizontal matchings, in that order. Count a **conflict** at $u$ if $P$ and $Q$ both cover $u$ but give it different partners. Put
$$
c(T)=\big|\{u\in V(P)\cap V(Q):P(u)\ne Q(u)\}\big|.
$$
There is no restriction on the number of dominoes in a floor.

The following results apply at every size.

* For a volume induction it suffices to lower $c$ whenever it is positive. An exact test identifies which conflicts persist under all flips in vertical planes.
* A minimum with $c>0$ has no empty detour or empty loop in the two-floor projection. This removes arbitrarily large regions by an area descent. A separate operation uses the next floor on either side to remove a conflict even when it lies on a straight path.
* A counterexample must exhibit two interacting cycle switches in opposite halves at the **same** set of midpoint crossings. This gives a second way to attack the problem by studying pairs of half-box tilings.
* [Theorem 7](#5-an-exact-two-floor-theorem-for-defects-on-one-side) gives a necessary and sufficient test for reaching zero conflicts without touching the adjacent floors when all outward crossings are along a single side of the base.
* [Theorems 8 and 10](#6-interior-sites-and-their-winding-numbers) characterize the obstruction when both floors have the same missing sites, and give a midpoint cut with a single missing site even at nonzero winding.
* [Section 7](#7-rearranging-supporting-chains-before-the-descent) and [Section 8](#8-choosing-the-holes-and-testing-unequal-outward-sets) give matching and winding criteria for preparing the central floors, including a necessary and sufficient test for a class of sequences that allow unequal outward sets.
* [Theorem 19 and Corollary 20](#excluding-cycles-in-an-arbitrary-strip-of-width-three) exclude all projected cycles at a suitable minimum in every $3\times M\times 2h$ box with $h\ge2$. Only paths remain, monotone along the strip after removing their endpoints. [Proposition 21](#a-consequence-in-rectangles-of-any-width) gives a related restriction in arbitrary rectangles.

All arguments below are deductive. The results stop short of a descent or a cut for every positive value of $c$.

## 1. Which midpoint conflicts are forced?

A vertical flip uses a square in a plane containing the vertical direction. A cut at height $j$ means no domino crosses from floor $j-1$ to floor $j$.

Let $S$ be the set of sites carrying a vertical domino through the midpoint. Remove these dominoes and reflect the upper half to give two tilings $X,Y$ of the same region
$$
W_h(S)=(D\times\{0,\ldots,h-1\})\setminus(S\times\{h-1\}).
$$
Read each half from its outside face towards the midpoint. Use the reduction of [the vertical-flip normal form](../notes/AXIS.md), deleting repeated horizontal edges that are consecutive in both their endpoint columns. In the reduced half let $F(X)$ be the horizontal dominoes in the last floor in the earliest placement. Equivalently they end chains of $h$ overlapping horizontal dominoes, one per floor. Define $F(Y)$ similarly. The half calculation is valid with the missing top sites. Each column stops after $h$ or $h-1$ cells, and the slides and cancellations use only the intervals up to actual occurrences. Moving events earlier leaves an even gap to the end in each column.

**Theorem 1.** The minimum of $c$ using just vertical flips, including flips across the midpoint, is the number of conflicts between $F(X)$ and $F(Y)$. The locations and both horizontal partners of these conflicts are forced. For $h\ge2$, zero minimum is equivalent to being able to empty two consecutive end floors of horizontal dominoes by vertical flips.

**Proof.** Reduce both halves and put them in their earliest placements independently. This realizes the claimed value. For the reverse bound consider the concatenation of the two reduced lists, the second in reverse order. Further cancellations can only remove occurrences across the join. Indeed at each step only a maximal occurrence on the left and a minimal occurrence on the right can be canceled. Removing such occurrences cannot expose an internal cancellation in either reduced list, since they cannot intervene between two remaining occurrences in a common column.

Suppose different terminal edges at the join meet at $u$. Neither can be removed first, because the next occurrence across the join at $u$ is the other one. The predecessor chains on the left and successor chains on the right are retained as well. They give a chain of length $2h$ in the fully reduced list, so the two dominoes are forced at their original levels by Theorem 3 of AXIS.md.

Conversely a chain of length $2h$ would have to use a horizontal domino on every floor of the concatenated placement. The two central dominoes of the chain must meet. Equal terminal copies would cancel, so distinct partners are necessary. Without a conflict the fully reduced list has height less than $2h$. In its earliest placement the number of empty horizontal floors at the top is even, by considering a column of a highest horizontal domino. Thus at least the top two floors have only vertical dominoes, giving a cut at $2h-2$. A forced conflict precludes emptying the end floors because its full chain is forced. $\square$

The conclusion at zero is a cut. The rest of the box may still require horizontal flips or trits.

**Corollary 2.** The general connectivity conjecture is equivalent to the following descent statement for boxes with all sides at least three. For a chosen even axis, from each tiling with $c>0$ one can reach some tiling with smaller $c$ by flips and trits. Intermediate values may rise.

**Proof.** Connectivity gives a path to the straight tiling along the chosen axis. In the other direction descend to zero and apply Theorem 1. The resulting cut reduces volume. Apply [the induction and base cases](../notes/PC4168.md#1-a-reduction-allowing-all-three-axes). $\square$

For the remainder suppose we are minimizing $c$ in a component, and $c>0$. Every actual conflict must be forced in the sense of Theorem 1, since reducing the halves can only retain a subset of the terminal edges. A common horizontal pair on the central floors may be flipped to a midpoint crossing pair without changing $c$.

## 2. A planar area descent

Superpose $P$ and $Q$, retaining the two colors of edges. Delete all common pairs by flips. Vertices with two edges are now exactly the conflicts. Paths and cycles alternate in color. A site in $S$ has neither edge. Another possibility with neither edge is a site where **both** central cells point away from the midpoint. To distinguish these cases let $A,B$ be the sites pointing away on the two floors, respectively. The endpoints of the paths are $A\mathbin{\triangle}B$, and the isolated sites outside $S$ are $A\cap B$.

Use two elementary operations.

1. Three consecutive sides of a unit square along a path or cycle have colors $P,Q,P$ or $Q,P,Q$. Flip the first and third edges to create a common pair with the middle edge, then flip this common pair to midpoint crossings. This removes at least two conflicts, including when the original cycle is a square.
2. At a turn with opposite corner in $S$, the two edges and the vertical at that corner admit a trit. It moves the turn to the opposite corner and leaves a vertical at the old corner. It preserves $c$ and the two sets $A,B$.

**Lemma 3 (empty detours).** Either of the following patterns permits a strict decrease in $c$, using only the two central floors.

* A simple cycle with all strictly interior grid sites in $S$.
* A simple subpath with distinct endpoints on a horizontal or vertical line, all its other vertices strictly on one side of the line, and the subpath longer than the straight segment joining its ends. Every grid site strictly inside the resulting polygon or strictly between the endpoints on the closing segment must be in $S$.

**Proof.** The polygons are simple lattice polygons with horizontal and vertical sides. Use induction on area in unit squares. If three consecutive actual path edges run around a unit square, use operation 1.

Otherwise consider a convex corner formed by two actual path edges. The incident unit square is inside the polygon. If the diagonally opposite vertex belongs to $S$, operation 2 removes that square from the enclosed area. If the new turn is strictly inside the old polygon, the same conditions hold for the smaller polygon. If it lands on the open closing segment, split the new path at its contacts with the segment. Some excursion still has length greater than its straight closing segment. Indeed the trit preserves length and a simple path contained in the segment has no excess length. Such an excursion lies in the remaining area, with empty interior and empty open base. Apply induction to it.

We verify that a usable corner exists. An opposite vertex that is unavailable must lie on the actual path. If a further side of the square on the boundary is an actual path edge through that vertex, we have three consecutive sides. If the vertex is a closing-segment endpoint, it is a convex corner with both incident square sides on the boundary. This gives three actual sides as well. In the remaining case the two square sides incident to the opposite vertex are interior edges of the polygon. At least three of the four incident unit squares are inside, so this boundary vertex is reflex. Each reflex vertex can account for at most one such convex corner, since there is a unique incident square with both sides at that vertex internal.

A simple orthogonal polygon has four more convex than reflex corners by its total turning angle. At most two convex corners are lost to the closing segment. Hence some actual convex corner is usable. The single-square case already has three actual sides, closing the induction. $\square$

**Corollary 4.** At a minimum, every projected cycle encloses a site of $A\cup B$ strictly inside it. In particular, if $A=B$ and every site of $A$ lies on the boundary of $D$, one can reach $c=0$ regardless of the density of horizontal dominoes.

**Proof.** Inside a cycle enclosing no site of $A\cup B$ there can be no path endpoint or isolated noncrossing site. An innermost such cycle has empty interior in the sense of Lemma 3. For the second assertion there are no paths, and a site on the boundary of the rectangle cannot be strictly inside a cycle. Repeatedly delete innermost cycles. $\square$

A further consequence holds if the sites in $A\cup B$ are all on the boundary and $A\mathbin{\triangle}B$ consists of just two adjacent sites. There is only one open path. Remove the cycles first, since the open path cannot be inside one. If the path has length greater than one, its union with the boundary edge between its endpoints is a simple polygon. The same corner proof applies, even if the path extends along the boundary line outside that edge. The closing edge has no interior lattice site. If an endpoint is straight instead of convex, it can block at most one corner by means of the closing edge, since just one interior square borders that edge. Charge that corner to the straight endpoint instead of losing a convex endpoint. Thus the two endpoints together still cost at most two corners. Repetition reduces the path to one edge, which gives no conflict.

## 3. How the next floors can help

Keeping $S$ fixed while working in each half separately is too restrictive. Here is an operation which temporarily removes two sites from $S$. Write $P^-,Q^-$ for the horizontal matchings on the floors immediately behind the corresponding central floors, farther from the midpoint.

**Lemma 5.** Suppose $u$ is a conflict, $uv\in P$, and $t$ is a perpendicular unit step. Set $a=u+t$, $b=v+t$, $a'=u+2t$, $b'=v+2t$. Suppose that

* $a,b\in S$ and $ua\in P^-$,
* $a'\in A\cap B$ and $bb'\in Q^-$.

Then four moves strictly decrease $c$. The roles of the halves may be exchanged.

**Proof.** Flip the two crossings at $a,b$ to copies of $ab$. On the $P$ side flip $uv,ab$ to $ua,vb$, then cancel $ua$ against its copy behind it. On the $Q$ side use the trit on $ab,bb'$ and the outward vertical at $a'$. This gives $aa'$ on the central floor, $a'b'$ behind it and an outward vertical at $b$. The conflict at $u$ disappears. At $a,b,a'$ at most one central matching now has an edge. At $v$ the other central matching has not changed and could not have agreed with $uv$ initially. There is no new conflict. $\square$

If $ab\in Q^-$, the second condition can be dropped. After the opening flip and the flip on $P$, cancel $ab$ on the $Q$ side and $ua$ on the $P$ side. This also uses four moves.

### A fixed-interface obstruction, checked by hand

Take $D=\{0,1,2\}\times\{0,1,2,3\}$, $h=2$. Abbreviate $(x,y)$ by $xy$. On both halves remove from the central floor all sites except
$$
01,\ 11,\ 21,\ 13 .
$$
These removed sites are $S$. In the first half take $P=\{11\!-\!21\}$, outward verticals at $01,13$, and
$$
P^-=\{00\!-\!10,\ 20\!-\!21,\ 02\!-\!03,\ 12\!-\!11,\ 22\!-\!23\}.
$$
Reflect in $x=1$ for the other half.

In either punctured half a trit needs three central cells forming a corner, which the four available sites do not contain. The only top horizontal edge cannot be canceled, since the two outer verticals leave no matching below using its copy. In detail, such a copy would leave row zero isolated with three cells. The two verticals are nonadjacent. Thus no sequence within the halves can change either terminal edge. The conflict at $11$ persists under this restriction.

Apply Lemma 5 with $u=11$, $v=21$ and $t=(0,1)$. The four moves leave $P=\{21\!-\!22\}$ and $Q=\{01\!-\!11,12\!-\!13\}$. These have disjoint vertex sets. Theorem 1 now gives a cut. The obstruction disappears as soon as we allow this change of the crossing set.

## 4. The two half switches that a counterexample needs

Write $X*Y$ for the tiling obtained by reflecting $Y$ back and joining the two halves at $S$. In particular $X*X$ reduces to the all-vertical tiling by vertical flips alone. Its list of horizontal edges can be read as a word followed by its reverse, so successive cancellations erase the whole word.

Let $b(X,Y)$ be 0 if $X*Y$ reaches the vertical tiling and 1 otherwise. It is symmetric by reflection, with zero diagonal. Join two half tilings by an **abstract exchange** if they differ on one chordless alternating cycle in $W_h(S)$. This comparison graph is connected. Split the symmetric difference into cycles, then split chords using the path argument of [Lemma 2 in CYCLES.md](../notes/CYCLES.md#1-eliminating-the-outside-tiling). Long exchanges are used to compare tilings, without being assumed legal moves.

**Theorem 6.** For a fixed even axis, failure of connectivity forces two disjoint chordless cycles of length at least eight, one wholly in each half, on which the mixed difference of the indicator of failure is nonzero. More precisely, for some $S$ there are neighboring half tilings $X_0,X_1$ and neighboring half tilings $Y_0,Y_1$ in the comparison graph such that their table $(b(X_i,Y_j))_{i,j=0,1}$, after choosing the order, is one of
$$
\begin{pmatrix}0&1\\1&0\end{pmatrix},
\qquad
\begin{pmatrix}0&1\\0&0\end{pmatrix}.
$$
In the first case one can take $X_0=Y_0$, $X_1=Y_1$.

**Proof.** Fix a crossing set $S$ for which some pair fails. Among all failing pairs with this $S$, take one at minimum distance $n$ in the comparison graph. Write a shortest path between its members as $Z_0,\ldots,Z_n$. For $n=1$ the diagonal and reflection give the first table. For $n\ge2$ take rows $Z_0,Z_1$ and columns $Z_{n-1},Z_n$. Each pair except $(Z_0,Z_n)$ has distance at most $n-1$, giving the second table. A four- or six-cycle could not change the entry in any row or column. The two differences are respectively $-2$ and $-1$. $\square$

This strengthens the location information in the mixed-difference method. Starting with these two particular cycles, one may append disjoint cycles until the nonzero signed difference is independent of the exterior, keeping both initial cycles. This follows by the exterior exchange argument of Section 5 of CYCLES.md. The appended cycles could cross the midpoint.

**Equivalent criterion.** Connectivity is equivalent to the following two statements over the punctured half boxes.

1. If $X,Y$ differ by one chordless exchange, $X*Y$ reaches the straight tiling.
2. For two chordless exchanges, one in each half, if three corners of their table reach the straight tiling, so does the fourth.

Theorem 6 gives sufficiency and connectivity gives necessity. In the first statement the disagreement is mirrored. In the second the two cycles can be unrelated, but three paths to a common tiling are available. One cannot concatenate these paths as if they left the unused half fixed.

## 5. An exact two-floor theorem for defects on one side

Return to the central pair of floors. Fix their outward vertical dominoes, so the available sites are $D\setminus A$ on the first floor and $D\setminus B$ on the second. In this section moves stay in these two floors. The midpoint crossings $S$ may change. The result applies to any such tileable two-floor region independently of the height of the original box.

**Theorem 7.** Suppose $A\cup B$ lies on a single side of the rectangle. Then the following are equivalent.

1. From a given tiling of the two floors one can reach $c=0$.
2. From every tiling one can reach $c=0$.
3. Both $A\setminus B$ and $B\setminus A$ admit planar perfect matchings.

For a single side, condition 3 means each consecutive run in each difference has even length. When it holds, the two-floor tilings are connected. There is no separation assumption. The one-side restriction is only used for sufficiency.

**Necessity.** At zero conflicts flip every common horizontal pair to two crossings. There are now no shared horizontal sites. Every site present on both floors must carry a midpoint crossing, since otherwise it would have two horizontal partners. Hence the sites present on just one floor must pair among themselves there. $\square$

### Completing the projection

Orient the rectangle with the specified side at the bottom of the page, at $y=0$. The central floors still refer to the vertical axis of the three-dimensional box. Fix auxiliary matchings of $A\setminus B$ and $B\setminus A$ in their respective missing floors. Draw these auxiliary edges only on the projection. They will never be moved.

Color the grid black and white. Direct first-floor edges from black to white and second-floor edges from white to black, including the auxiliary edges. At every site the number of incoming and outgoing edges is equal. Indeed a site supporting a midpoint crossing or missing on both floors has no edges, and otherwise there is one edge on each floor. Cancel oppositely directed copies in the drawing. Throughout, convert any pair of **actual** common edges to two midpoint crossings by a flip. An auxiliary edge canceled in the drawing by an actual edge still represents a fixed missing pair on one floor and an actual domino on the other.

The directed edges give an integer height $H$ on the unit squares, with exterior height zero. Across each surviving arrow the height on its left exceeds the height on its right by one. Across an edge without net flow the two heights agree. For example the directed drawing after cancellations consists of vertex-disjoint oriented simple cycles. Sum their signed interior indicators, positive for counterclockwise orientation. This gives precisely those height differences. Neighboring heights differ by at most one.

### Lowering the absolute height

Suppose the largest height $K$ is positive. We show that one face of height $K$ can be lowered by one, leaving all other heights unchanged. An edge of a maximum square facing lower height carries an arrow around the square. Away from the base $y=0$ every such arrow is an actual domino.

Two **opposite** actual sides facing lower heights are in the same floor, since their arrows run around the square and their initial vertices have the same checkerboard color. Flip them. This subtracts one counterclockwise unit circulation from that square, even if one of the two new edges cancels an edge in the drawing. Clean up actual common pairs as before. Two **adjacent** actual sides facing lower heights are in different floors. If the opposite corner carries a midpoint crossing, the trit has the same effect on circulation.

Take the highest row of squares of height $K$, and a maximal consecutive run in that row. The north side of each square in the run faces lower height.

* If the row is above the bottom row, every south side is actual whenever it carries an arrow. If any square faces lower height to the south, use the opposite-side flip. Otherwise the entire run has height $K$ immediately below it. A run of length one admits an east-west flip. For a longer run use its leftmost square. Its north and west sides face lower heights. The four faces incident to its southeast vertex all have height $K$, using the second square in the run and the two squares below. This vertex is strictly interior. It has no incident arrow, no missing cell and no actual common pair after cleanup. It therefore carries a midpoint crossing. Use the trit.
* If the highest row of height $K$ is the bottom row, the south side of each such square faces the exterior. Use a north-south flip wherever the south arrow is actual. If no such flip is available, each square in the run has an auxiliary south arrow. The two auxiliary matchings have disjoint vertex sets, so consecutive auxiliary edges are impossible. The run has length one and the east-west flip applies.

If there is a negative height, one may apply the same argument with the two floors interchanged, which negates the heights. Each step decreases $\sum |H|$ by one. At height zero throughout, the only remaining actual horizontal edges are the copies opposite auxiliary edges. This is the same tiling for every starting point. It has zero conflicts, proving sufficiency and connectivity. For a degenerate rectangle of width one the drawing has no cycles, and the cleanup already gives this conclusion. $\square$

**Consequence for boxes.** For any $2h\ge4$, condition 3 with all outward sites on one side of the base guarantees a reachable cut at height $2h-2$ by Theorem 1. If a component with positive minimum $c$ has such a one-sided configuration, at least one of the two differences has an odd run. In that case any route to zero conflicts must change an outward crossing.

## 6. Interior sites and their winding numbers

Suppose for now that $A=B=F$, anywhere in the rectangle. We call the sites of $F$ holes in the central pair. There are no auxiliary edges. After common pairs have been converted to crossings, the projection consists of disjoint oriented loops. Use the same signed height $H$ as in Section 5.

At a hole $p$ all incident faces have the same height, counting the exterior as a face. Call this value $w(p)$. It is the sum of the signs of the loops enclosing $p$.

**Theorem 8 (fixed common holes).** With the outward dominoes fixed, a tiling reaches $c=0$ if and only if $w(p)=0$ at every hole.

**Proof.** A flip across the midpoint has zero effect on the directed drawing. A flip in one floor or a trit changes just one face height by one in absolute increment. Its square cannot contain a hole, since a trit uses at least one cell at each of the four sites and a planar flip uses all four. Thus the winding numbers at holes are invariant. At zero conflicts only common pairs remain in the projection, giving zero height.

Conversely take a positive global maximum and its highest run as in Section 5. Every edge facing a lower value is actual. Either two opposite sides allow a flip or the four faces meeting the southeast vertex of the leftmost square all have that positive maximum value. The latter vertex cannot be a hole because all hole heights vanish. It is a crossing after cleanup. Use the trit, and treat negative values by interchanging floors. The sum of absolute face heights decreases to zero. $\square$

This identifies a genuine obstruction to using only the two central floors. It need not obstruct a cut of the full box. In particular we can change which cut we seek.

### Tightening a loop around an obstacle

**Lemma 9.** Let $L$ be a projected loop. Among the sites strictly inside $L$, let $K$ consist of all holes and all vertices of other loops. Suppose $K$ is nonempty. By moves on the central pair one can replace $L$ by loops lying within the axis-aligned bounding rectangle of $K$ enlarged by one site in each direction. The other original loops are unchanged. If $K$ fills a square of sites, including a singleton, one can leave exactly the perimeter of the enlarged square.

**Proof.** Consider the unit faces inside $L$ alone, ignoring orientations of the other loops. If the top of $L$ is more than one unit above $K$, take a topmost run of these faces. Each north edge belongs to $L$. If a face in the run has no inside face immediately below, its south side also belongs to $L$. The two arrows run in opposite directions along those parallel sides and hence lie on the same floor. Flip them and remove any common pairs thereby created. If all faces in the run have inside faces below, a run of length one admits the analogous east-west flip. In a longer run, the southeast vertex of the leftmost face is strictly inside $L$ and above $K$. It is a midpoint crossing, so use a trit at the northwest corner.

Each move subtracts the oriented boundary of one exposed face, with sign chosen according to $L$. Thus the resulting drawing for this loop bounds the old inside with that face removed. The removal can split the region but does not create an enclosed void, since the deleted face met the exterior along an edge. No vertex of $K$ is touched. The same argument works on all four sides and on each resulting loop, using the original bounding rectangle as the limit. The sum of the enclosed areas being shortened strictly decreases. Discard any resulting loops enclosing no obstacles by Lemma 3, innermost first.

If $K$ fills a square of sites, its sites stay together inside one loop. Indeed a grid edge between adjacent sites of $K$ cannot cross a disjoint grid loop. Once the loop has been confined as above, its available vertices are all on the one-site-wide perimeter of the enlarged square. The graph induced by those vertices is a single cycle, which forces the claimed result. $\square$

### A cut even at nonzero winding

**Theorem 10 (one common hole).** Suppose $h\ge2$ and the two outward sets are the same singleton $\{p\}$. Then a cut **at the midpoint** is reachable by moves in the two central floors, for any number of projected loops and either sign of winding.

**Proof.** On either side, the $h-1$ floors behind the central pair form a tiled rectangular prism with just one cell removed at $p$ on its end face. Its original volume must be odd. Thus both base lengths and $h-1$ are odd. The missing site has the majority checkerboard color. Numbering coordinates in $D$ from zero, the two coordinates of $p$ therefore have the same parity.

Clear common pairs and erase all loops not enclosing $p$, innermost first. All remaining loops are nested around $p$. Apply Lemma 9 from the inside out. The first loop becomes the perimeter of the $3\times3$ square centered at $p$. Together with $p$ it fills that square. The next becomes the perimeter of the $5\times5$ square, and so on. The moves stay inside the loop being treated. In particular the required squares fit even when $p$ is near the boundary.

After $k$ loops the occupied projected sites together with $p$ fill the square of radius $k$ in the maximum norm. For $k=0$ this means just $p$. All other sites carry midpoint crossings. The four margins between this odd square and $D$ have the same parity, by the coordinate parity just proved. If even, the outside tiles in even-width strips. If odd, tile the first surrounding perimeter by consecutive pairs around its even cycle, leaving even margins. In either case flip the pairs of midpoint crossings given by this tiling. There are no midpoint crossings left. $\square$

For example a single oriented ring around a central hole cannot reach zero conflicts with those outward dominoes fixed, by Theorem 8. Theorem 10 obtains the other cut without changing the winding. This is why the induction can usefully allow either a strict conflict decrease **or a cut**.

**Corollary 11.** Suppose $A=B=F$ and each loop encloses at most one hole. For $p\in F$ let $k_p$ be the number of loops surrounding it. A midpoint cut is reachable if the rectangle left after removing the squares of radii $k_p$ about the respective holes is tileable.

**Proof.** Discard loops enclosing no hole. The groups of nested loops belonging to different holes have disjoint interiors. Tighten each group as in Theorem 10. The remaining crossings occupy exactly the indicated complement. Flip them in pairs. $\square$

## 7. Rearranging supporting chains before the descent

The previous results need not start with equal outward sets. For instance, if $p\in A\cap B$ and both $A\setminus\{p\}$ and $B\setminus\{p\}$ are tileable, pair the outward verticals on their respective interfaces by flips. This leaves just $p$ on each side. Theorem 10 gives the midpoint cut. The two initial sets can be large, different and internal.

There is a more general test using the full depth of the two halves. Keep $S$ fixed during this first stage. Write $J_X=F(X)$ and $J_Y=F(Y)$ for the two forced terminal matchings of Section 1. For a proposed common set of holes $F\subseteq D\setminus S$ put
$$
R=D\setminus(S\cup F).
$$

**Lemma 12.** By vertical flips separately within the halves, we can arrange $A=B=F$ precisely when $D[R]$ has a perfect matching containing $J_X$ and a possibly different perfect matching containing $J_Y$. Both prescribed matchings must be supported on $R$. Every such pair can be installed.

**Proof.** The chains of height $h$ force the terminal edges. In the earliest placement of each reduced half all remaining present terminal sites point outward. Any desired matching on these sites can be added by flipping pairs of those vertical dominoes. The two constructions are independent. $\square$

Thus the single-hole theorem is applicable whenever the two matching tests work for the same singleton. For more holes one can also decide whether the choices of matchings can cancel every winding.

**Theorem 13 (an exact test for a two-stage procedure).** Fix $F$. Consider vertical flips inside the two halves keeping $S$ fixed, ending with $A=B=F$, followed by arbitrary moves in the central pair keeping $F$ fixed. Reaching zero conflicts by this procedure is decidable by two planar matching tests and a system of integer difference constraints.

**Proof.** Apply Lemma 12, and let $P_0,Q_0$ be any resulting perfect matchings of $D[R]$ containing their respective prescribed edges. Compute the height $H_0$ of their superposition as in Section 5. We work on the faces of the full rectangle, including a single exterior face. Orient every grid edge $e$ from black to white and write $l(e),r(e)$ for its left and right faces.

For a new first matching $P$, the signed difference $P-P_0$ of the edge indicators is a circulation, as the covered sites are unchanged. Thus for an integer face function $p$ vanishing on the exterior,
$$
P(e)=P_0(e)+p(l(e))-p(r(e)).
$$
This follows directly by summing signed interior indicators of the alternating cycles of the difference. Conversely any face function giving legal zero-one values yields a matching on the same sites, since the added circulation has zero divergence. At a black site all grid edges point out and at a white site all point in, so the total incident count is unchanged.

Impose the following bounds on this displayed expression for each edge.

* Require zero off $D[R]$.
* Require one on $J_X$.
* Require a value between zero and one elsewhere.

Use independent variables $q$ and the corresponding bounds for $Q_0,J_Y$, with the **same** black-to-white edge convention. The actual projection reverses the second matching's arrows, so the new height is $H_0+p-q$. Require
$$
p(f)-q(f)=-H_0(f)
$$
at every face $f$ incident to a hole in $F$. The two exterior values can be identified and jointly set to zero.

Every inequality is of the form $x_v-x_u\le b$ with integral $b$, using both directions for equalities. Insert a directed edge from $u$ to $v$ of weight $b$. A negative cycle rules out a solution by summation. Otherwise shortest distances from a new vertex with zero-weight edges to all variables satisfy every inequality and are integral. Subtract the common exterior value. This gives the required matchings, which can be installed by Lemma 12. The winding conditions are necessary and sufficient for the remaining stage by Theorem 8. $\square$

Taking $F$ on the boundary alone requires no extra winding constraints. One can also choose a set of pairwise disjoint adjacent pairs in $S$, flip those crossings to horizontal copies, and rerun the test on the resulting smaller crossing set. The fixed-interface example in Section 3 illustrates why such changes must be allowed in a general proof.

## 8. Choosing the holes and testing unequal outward sets

There is a single matching problem for the choice of a common set, before imposing any winding conditions. It also controls procedures in which the outward sets are allowed to differ.

**Proposition 14.** Make two copies of $D\setminus S$. In the first delete the endpoints of $J_X$ and in the second delete the endpoints of $J_Y$. Keep the grid edges in each copy. Wherever both copies of a site remain, join them by an edge of cost one. All grid edges have cost zero.

* The perfect matchings of this bipartite graph correspond to the choices in Lemma 12 with $F$ variable. The edges of cost one specify $F$.
* If the minimum cost is zero or one, a cut is reachable for $h\ge2$.
* For a boundary-only test, forbid cost-one edges at interior sites. Any perfect matching in the resulting graph gives a cut for $h\ge2$.

**Proof.** Reverse the checkerboard coloring in the second copy. A matching edge between the copies reserves the same site as an outward site on both floors. It represents two outward dominoes, **not** a midpoint crossing. After these edges are selected, a perfect matching is exactly an independent completion of each set of forced edges, by Lemma 12. Cost zero already gives a cut behind a central floor. Cost one gives Theorem 10. Boundary holes have winding zero, so the last assertion follows from Theorems 8 and 1. $\square$

Every feasible cost satisfies
$$
|F|\equiv (h-1)|D| \pmod 2
$$
by the volume behind a central floor. In a component missing every cut the graph must therefore lack a perfect matching or have minimum cost at least two in the even case and at least three in the odd case. In addition every perfect matching must use an interior edge between the copies.

**Theorem 15.** The following two procedures can reach zero conflicts from exactly the same starting tilings.

1. Make vertical flips separately in the halves at fixed $S$. Then use moves in the central pair, allowing also flips that turn pairs of outward dominoes on either side into horizontal copies. In this second stage no new outward dominoes are allowed.
2. Choose some common $F$ and use the two stages of Theorem 13.

In particular a negative result for every $F$ also rules out success by preparing **unequal** outward sets and then working just in the central pair.

**Proof.** Procedure 2 is a special case of procedure 1. For the converse take a successful sequence of the first kind. Every pair of outward dominoes removed during the second stage was present at the start of that stage. Its four cells are untouched up to its removal. Commute all these flips to the start of that stage and include them in the first stage. They are vertical flips within the respective halves and preserve the crossing set there.

Write $A,B$ for the resulting outward sets. The remaining moves are central and leave $A,B$ fixed. At their endpoint, remove common horizontal pairs by flips across the midpoint. By the necessity argument of Theorem 7 the remaining horizontal edges give a matching of $A\setminus B$ in the second floor and of $B\setminus A$ in the first. Use these very matchings to flip the corresponding outward pairs on their missing sides, placing horizontal copies. The added central edges now agree with their opposite edges and there are still no conflicts.

These last flips too can be performed before any of the central moves. On the side where each is performed, the outward dominoes have been fixed for that whole sequence. All the transposed flips belong to the first stage, and leave exactly $F=A\cap B$ on each side. This gives procedure 2. $\square$

Consequently, for a given starting tiling, one may take the earliest placements with outward sets $U_X=(D\setminus S)\setminus V(J_X)$ and $U_Y=(D\setminus S)\setminus V(J_Y)$. The precise criterion for these procedures is to leave some shared subset $F$ and pair the sites of $U_X\setminus F$ and $U_Y\setminus F$ separately so that all windings at $F$ vanish. Proposition 14 handles the pairing condition with variable $F$. Theorem 13 handles the extra winding condition for a specified $F$. The first test by itself does not decide the second.

### A geometric certificate for failure of the winding test

Fix a feasible $F$ in Lemma 12. For $i=X,Y$ write $L_i(e),U_i(e)$ for the lower and upper bounds on the matching indicator in Theorem 13. Thus these are $0,0$ off $D[R]$, $1,1$ on $J_i$, and $0,1$ otherwise. Form two copies of the face adjacency graph of the rectangle, one for each side, retaining the edge labels $e$ and both directions of travel. Identify the two copies of the exterior and of every face incident to a site in $F$. A walk can change copies only at an identified face.

For a closed walk $C$ record which copy is used at each step. Count a crossing of $e$ from $r(e)$ to $l(e)$ as positive and the reverse as negative. Define
$$
B(C)=\sum_{\text{positive steps}}U_i(e)-
      \sum_{\text{negative steps}}L_i(e).
$$
Let $m_e$ be the number of positive minus negative crossings of $e$ over both copies. There is an integer function $t$ on grid sites, unique up to a constant, satisfying
$$
t(b)-t(w)=m_e\qquad(e=bw,\ b\text{ black},\ w\text{ white}).
$$
Indeed the signed sum of these prescribed differences around each unit face is zero by conservation of the projected walk at that face. Summing over the faces inside any simple grid cycle gives consistency around that cycle, so the differences can be integrated along grid paths.

**Proposition 16.** The winding test for $F$ succeeds if and only if every such closed walk satisfies
$$
\sum_{b\in R,\;\text{ black}}t(b)-\sum_{w\in R,\;\text{ white}}t(w)\le B(C).
$$
If it fails, there is a violating simple directed cycle in the identified graph, using both copies. In particular it must change copies at two or more distinct identified faces.

**Proof.** Use $P_0$ as the reference matching for **both** face functions. In the notation of Theorem 13 these functions are $p$ and $q-H_0$, because the edge differences of $H_0$ are $P_0-Q_0$. They agree precisely as required at the identified faces. For either copy the difference constraints now have weights $U_i(e)-P_0(e)$ on positive steps and $P_0(e)-L_i(e)$ on negative steps. The length of a closed walk is therefore
$$
B(C)-\sum_e m_e P_0(e).
$$
Since $P_0$ covers exactly $R$, the last sum is the black sum minus the white sum in the statement. The choice of additive constant for $t$ cancels. Apply the negative cycle criterion from Theorem 13. A negative closed walk contains a negative simple directed cycle by splitting at repeated vertices. Neither copy on its own can contain one, since it has a feasible matching. $\square$

For a projected simple counterclockwise boundary the function $t$ can be taken to be one inside and zero outside. The inequality then compares the color imbalance inside with the available outward matching capacity, subtracting forced inward edges. The general statement keeps walks whose projection intersects itself, since simplicity in the two copies does not imply simplicity after projection.

## 9. What the next floors force around an interior site

We now allow the outward sites to change. Work at a positive minimum of $c$ in a move component, with actual common pairs cleaned up as in Section 2. No assumption that $A=B$ is needed.

**Lemma 17.** Suppose a projected cycle is the eight-site perimeter of a $3\times3$ square, and its center $p$ belongs to $A\cap B$. On **each** floor immediately behind the central pair, at least two perimeter sites must carry vertical dominoes pointing still farther from the midpoint. No two of these sites are neighbors on the perimeter. If there are exactly two on one side, they are opposite side midpoints of the square.

**Proof.** Work on the first side with matchings $P,P^-$. Call the four perimeter sites adjacent to $p$ side midpoints and the other four corners. We first rule out every perimeter edge in $P^-$.

Indeed, if such an edge is also in $P$, cancel the two copies. Both endpoints cease to be conflicts. Otherwise it belongs to $Q$ in the central pair. Write it as $ar$, with $a$ a side midpoint and $r$ a corner. Let $b$ be the other side midpoint adjacent to $r$. The square has cyclic order $p,a,r,b$. Its central edge $rb$ belongs to $P$, its rear edge $ar$ belongs to $P^-$, and $p$ carries the outward vertical on this side. A trit replaces these by central $bp$, rear $pa$ and an outward vertical at $r$. The conflict at $r$ disappears. No conflict arises at $p$ because its other central cell still points outward. Only $b$ could otherwise change its conflict status, and it was already a conflict. This contradicts minimality.

Mark the perimeter sites with a vertical going farther back. Adjacent marks could be flipped to put a perimeter edge in $P^-$, which we have just excluded. Each unmarked side midpoint must have a horizontal rear edge directed radially outward, since $p$ is occupied and both perimeter edges are ruled out. An unmarked corner has only the two exterior directions available. Whichever it takes, the side midpoint next to it on that side must be marked. Otherwise the two parallel rear edges can be flipped to create a perimeter edge, again impossible.

Thus every corner is marked or neighbors a marked side midpoint. A marked corner accounts for just itself and a marked side midpoint accounts for at most two corners. Covering all four requires at least two marks, and equality requires two opposite side midpoints. The same proof applies on the other side. $\square$

The restriction holds after arbitrary rearrangements behind the central floors preserving the outward dominoes. In particular put the rear $h-1$ floors of one half into their earliest reduced placement from the outside, with the sites of $A$ or $B$ missing on their last floor. The unmarked perimeter sites now have **forced** terminal edges of that shorter half. There are at least four of them, since the marks are independent on an eight-cycle. Each such edge goes outside the square and ends a chain of length $h-1$. The four terminal edges are distinct. Their earlier chains need not be disjoint.

**Corollary 18.** For a box of height four, at a positive component minimum of $c$, every projected cycle strictly encloses at least two sites of $A\cup B$. For any even height at least four, if a cycle encloses just one such site, the configuration of Lemma 17 and the forced rear edges just described can be reached without increasing $c$.

**Proof.** The case of no enclosed sites was excluded in Corollary 4. With just one, the site must belong to $A\cap B$. An endpoint of a path inside the cycle would require a second endpoint there, since the path cannot cross the cycle. Choose an innermost cycle enclosing the site. There are no other cycles inside it, by Corollary 4, and the remaining interior sites carry midpoint crossings.

Apply the tightening proof of Lemma 9 inside this cycle. The proof is local, so paths or unequal outward sets outside the cycle do not matter. A trit preserves $c$. A planar flip at opposite loop edges cannot increase $c$ because all four sites are already conflicts. Cleanup preserves $c$. Thus at a minimum this gives the eight-site perimeter with no change in $c$. The rearrangements behind the central pair do not change $c$ either. In height four there is no floor farther back on either side, so the required marks of Lemma 17 cannot exist. $\square$

This conclusion concerns a minimum under all moves. Theorem 8 alone would leave the winding at the center unchanged. The reduction in Lemma 17 uses a move outside the two central floors.

### Excluding cycles in an arbitrary strip of width three

**Theorem 19.** Suppose $D$ has width three and $h\ge2$. Among the tilings of a component minimize $c$ and then maximize the number of projected path endpoints after cleanup. There are no projected cycles. More generally, along any path a turn across the entire strip followed by a return in the opposite longitudinal direction has an endpoint within one step of the turning row on at least one arm.

**Proof.** Three consecutive sides of a unit square in the projection are impossible by Section 2. Write the three sites of each row across the page. We exclude the following pattern, in which $ur,ra,as,sv$ are consecutive projected edges and both $u,v$ have degree two. The two rows above it are labeled for use only when they exist.
$$
\begin{array}{ccc}
x'&y'&z'\\
x&y&z\\
r&a&s\\
u&p&v
\end{array}
$$
Neither $up$ nor $vp$ can occur, by the three-side rule, so $u,v$ must both continue down the page. If $p$ is a midpoint crossing, a trit moves the turn at $r$ to $p$, giving the three sides $pa,as,sv$. If $p$ is a path endpoint, its edge must point down. The downward edges at $u,v$ are in opposite floors, so one is in the same floor as the edge at $p$. Flip these parallel edges. This cannot increase $c$ since the four sites were already matched on that floor and actual common pairs had been removed. It creates $up$ or $vp$, giving the forbidden three sides. If any common pair was created, $c$ has already decreased. Therefore $p\in A\cap B$.

Neither rear floor can use any of $ur,ra,as,sv$. If the edge agrees with the central edge on this side, cancel it. Otherwise use the trit of Lemma 17 in the square at the corresponding corner $r$ or $s$. This loses a conflict at the corner and creates none at the common hole $p$.

Mark sites going farther back on a rear floor. At $r,a,s$ the only possibilities are a mark or an edge going up the page, by the strip walls and the occupied site $p$. Adjacent sites in this row cannot both be marked or both point up. Either case allows a rear flip producing a forbidden edge.

On the side having $ra$ in its central matching the downward edge at $u$ belongs to that same matching. The rear site at $u$ must therefore be marked. It cannot point down by cancellation, up by the preceding exclusion, or right to $p$. Hence $r$ is unmarked, and the pattern across $r,a,s$ is unmarked, marked, unmarked. On the other side use $v$ instead of $u$ to obtain the identical pattern.

Both rear floors consequently have $rx,sz$. At $y$ a mark would neighbor the mark at $a$ and allow a flip to $ay$. This in turn would allow flipping $ay,rx$ to create the forbidden $ra$. No horizontal neighbor other than $y'$ is available to $y$. Thus both rear floors contain $yy'$. In particular both displayed upper rows exist and none of $x,y,z,y'$ is an outward site on either side.

It remains to examine the central pair above the turn.

* If neither $xy$ nor $yz$ occurs, $x,y,z$ are all midpoint crossings. Indeed each site has at most one other possible neighbor and common pairs have been cleaned up. Open $x,y$ into copies of $xy$. On the side with $ra$ flip $ra,xy$ into $rx,ay$ and cancel $rx$ against the rear copy. Only $r$ loses a conflict and only $y$ gains one. Both $r,x$ are now endpoints and no old endpoint was lost, contradicting the secondary maximum.
* If exactly one edge occurs, its two ends must continue upward, giving three consecutive sides of a square.
* If both occur, $x$ must continue to $x'$ and $z$ to $z'$. Neither $x'y'$ nor $y'z'$ can occur, again by the three-side rule. Thus $y'$ is a midpoint crossing. A trit moving the turn at $x$ to $y'$ now gives the three sides $y'y,yz,zz'$.

This excludes the pattern. A highest row of a cycle would have to use all three sites, since a run of just two would have both arms descending and give three sides of a square. Its two arms have degree two, so the excluded pattern would occur. The same argument applies at either end of the strip by reflection. $\square$

**Corollary 20.** For a box with one side three and any chosen even axis of length at least four, the conflict problem reduces to open paths. At the extremum in Theorem 19, deleting both endpoint vertices of each path leaves paths monotone in the longitudinal coordinate, allowing steps within a row. In particular if the outward sets agree at this extremum, the minimum is zero.

**Proof.** A reversal of longitudinal direction in the shortened path would have a horizontal run between the two longitudinal steps. A run of length one gives three sides of a square. A run of length two has both arms of degree two in the original path, contradicting Theorem 19. Equal outward sets give no path endpoints. $\square$

### A consequence in rectangles of any width

**Proposition 21.** At a minimum of $c$, consider the consecutive edges $ur,ra,as,sv$ of the displayed array in Theorem 19, with both arms continuing straight down one further step. The three columns may now lie anywhere in $D$. On the side with central edge $ra$, at least one of $r,a,u$ is marked on the rear floor. On the other side at least one of $s,a,v$ is marked.

In particular in height four there is no such pattern. Every projected cycle at a minimum in height four must span at least four rows and four columns, regardless of the dimensions of the base.

**Proof.** The proofs that $p$ is a common hole and that neither rear floor can use $ur,ra,as,sv$ only require the two straight continuations. Work on the side having $ra$. Suppose none of $r,a,u$ is marked. The rear edge at $a$ must point up. The one at $r$ cannot also point up because a flip would produce $ra$, so it must point left. The one at $u$ cannot point down because the central edge there points down on this side. It cannot point up or right, so it too points left. A flip on these two leftward edges produces $ur$, which was excluded. Reflect for the other side.

In height four marks are impossible. A cycle contained in three consecutive columns must use all three in its highest row by the three-side rule. Neither descending arm can turn inward in the next row by that same rule, and neither can go outside the three columns by hypothesis. This gives the forbidden straight continuations. Exchange the coordinate directions for the row bound. $\square$
