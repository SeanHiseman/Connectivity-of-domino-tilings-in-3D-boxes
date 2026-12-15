# Connectivity of two floors with missing boundary cells

Let $D$ be a rectangle of grid sites, with at least two rows and two columns. Take two copies of $D$, with horizontal adjacency within each copy and vertical adjacency between corresponding sites. Remove cells at boundary sites, at most one of the two cells at any site. Assume the remaining region is tileable. Moves are flips and trits within the two floors.

**Theorem 1.** If all missing cells lie along one side of the rectangle, all tilings are connected. The missing cells may be in either floor, with no restriction on the gaps or their checkerboard colors.

**Theorem 2.** If exactly two cells are missing, all tilings are connected. The two boundary sites may lie on any sides and their missing cells need not be in the same floor.

These statements give cut criteria in boxes of arbitrary height. They apply to two consecutive floors when the missing cells are occupied by fixed dominoes leaving those floors. We first prove a more general result which permits arbitrarily many missing cells on three sides under a sign condition. [Theorem 8](#5-cutting-a-whole-side-face) gives a sufficient condition for cutting off an entire side face in a box of arbitrary even height. Only a band of depth $\lfloor w/2\rfloor+1$ needs to avoid crossings between consecutive pairs of floors, where $w$ is its width. [Corollary 9](#detecting-such-a-band-after-flips) tests whether flips in one direction can produce that band.

## 1. Boundary values of the signed height

Color the sites of $D$ black and white. Direct horizontal dominoes from black to white on the first floor and from white to black on the second. Let $A$ be the resulting signed flow on the grid edges. A vertical domino between floors is called a crossing. Flip any actual copies of the same horizontal edge on the two floors to two crossings. Repeat this cleanup after moves when necessary. Cleanup does not change $A$.

At a site $v$ with a missing cell there is just one arrow. The divergence $d(v)$, outgoing minus incoming, is $+1$ or $-1$ and is determined by the missing cell. Everywhere else $d(v)=0$. The total divergence is zero.

Traverse the perimeter counterclockwise. Assign an integer $g(e)$ to each perimeter edge so that at every boundary site
$$
g(e_{\rm out})-g(e_{\rm in})=-d(v),
$$
using the outgoing and incoming perimeter edges in that traversal. The values exist and are determined up to one common constant. Add this counterclockwise perimeter flow to $A$. The sum is an integral circulation, so it is given by integer face heights $H$ with exterior value zero. Indeed decompose the circulation into directed cycles and sum their signed interiors. On an internal edge the height on the left minus the height on the right is the actual signed flow in that direction. On a perimeter edge read counterclockwise the interior face height minus $g(e)$ is the actual signed flow.

It is convenient to give every perimeter edge a separate exterior square, the unit square just across that edge, of prescribed height $g(e)$. There are no exterior squares at the four diagonal corners. Now every grid edge reads as the difference of its two neighboring heights, including the exterior squares when appropriate.

**Lemma 3.** Any two squares incident to a common grid site have heights differing by at most one, including the prescribed exterior squares.

**Proof.** At an interior site, reading the differences around the site gives either all zeros or one $+1$ and one $-1$ among zeros, by the incoming and outgoing arrows. At a boundary site include the step between the two prescribed exterior values to close the list. At a site without a missing cell this step is zero. With a missing cell there is just one nonzero actual step and the closing step cancels it. In every case the range is at most one. $\square$

## 2. A sufficient boundary condition

Orient the drawing and normalize $g$ as follows.

* All exterior squares to the south have height zero.
* On each of the west and east sides separately, both $\max(g,0)$ and $\max(-g,0)$ are nondecreasing from south to north.
* The north side is unrestricted.

Thus on either vertical side the values can stay zero and then move away from zero in one direction. The directions on the two sides can differ.

**Theorem 4.** Under these conditions all tilings reach the same tiling by flips and trits.

If all missing cells lie along the north side, take $g=0$ along the other three sides. This proves Theorem 1 from Theorem 4. For two missing cells, one has divergence $+1$ and the other $-1$. Set $g$ equal to zero except on a perimeter arc joining them, where it has constant value $1$ or $-1$ as prescribed by the jumps. For sites on one side take the intervening interval on the north side. For adjacent sides take the route through their common corner and make one side north. For opposite sides put them west and east and join via the north side. These choices also work at corners, proving Theorem 2 from Theorem 4.

### The heights forced by the boundary

For an interior unit face $f$ let
$$
P(f)=\max\left(0,\ \max_b \{g(b)-\|f-b\|_\infty\}\right),\qquad
Q(f)=\max\left(0,\ \max_b \{-g(b)-\|f-b\|_\infty\}\right)
$$
where $b$ runs over the exterior squares and distance is measured between square centers. We use $g(b)$ for the value on the corresponding perimeter edge. A shortest chain of side or corner contacts from $b$ to $f$ can be taken inside the rectangle after the first step. Thus Lemma 3 implies that $P(f)>0$ forces $H(f)\ge P(f)$, and $Q(f)>0$ forces $H(f)\le -Q(f)$. They cannot both be positive by tileability.

Both $P$ and $Q$ are nondecreasing as one moves north within a column. For a north boundary contribution the distance can only decrease or stay unchanged. For a west or east contribution one may move its exterior square one step north as well, keeping distance unchanged and not decreasing the relevant positive part. If it is already the highest square on that side, leaving it fixed does not increase the distance. The south side supplies no positive contribution.

The same lower bound holds when stepping from the top row to the north exterior square. In detail, for a contribution from the north side, successive prescribed values there differ by at most one and the horizontal distance along that side is no larger than the original maximum-norm distance. For a positive contribution from the west, move its source to the highest west square. If the target column has index $j$ starting at zero on the left, the prescribed height can drop by at most $j+1$ from this source to the north exterior square above the target. This follows by the corner step of Lemma 3 and $j$ steps along the north side. The original distance was at least $j+1$. The east side works identically. Thus $\max(g,0)$ immediately above the top row dominates $P$ there, and $\max(-g,0)$ dominates $Q$.

We will reach precisely $H=P-Q$. This includes cases in which nonzero heights are unavoidable and no tiling with only crossings and isolated horizontal pairs exists.

## 3. Removing all excess height

**Proof of Theorem 4.** Call a face excessive when $H(f)>P(f)$. Choose an excessive face of largest height $k$ among excessive faces, then a southernmost one among these. In particular $k>0$.

No square touching this face, even at a corner, can have height greater than $k$. For a prescribed square an adjacent value at least $k+1$ would force $P(f)\ge k$. For an interior neighbor of height at least $k+1$, maximality says that this height is forced by $P$ there. The formula for $P$ changes by at most one between touching faces, giving the same contradiction.

The square just south of $f$ has height strictly less than $k$. If interior and of height $k$, it would either be excessive farther south or force $P(f)\ge k$ by monotonicity. If exterior it has height zero. Thus the south side carries an actual counterclockwise arrow around $f$. The same argument holds for every excessive face of height $k$ on that row.

If any of these faces has a lower northern neighbor, its opposite north and south arrows run counterclockwise and belong to the same floor. Flip them. This decreases just that face by one. We can now suppose that every such face has northern neighbor of height $k$.

**Claim.** If the west neighbor of $f$ has height $k$, its northwest vertex carries a crossing. The reflected assertion holds on the east side.

If the west neighbor is interior and excessive, its northern neighbor has height $k$ by the preceding case distinction. If its height is forced, monotonicity and the top-row bound from Section 2 imply that its northern neighbor has height at least $k$. It cannot be higher since it touches $f$. If the west neighbor itself is exterior, the next west exterior square to the north has height at least $k$ by the side condition and at most $k$ by contact with $f$, whenever it exists. At the northwest corner of the rectangle there is no fourth square and no further edge to check.

In all cases every incident grid edge at the northwest vertex has zero actual flow. This excludes a missing cell, which would give one arrow. After cleanup the vertex must therefore carry a crossing, proving the claim.

We can now decrease $H(f)$ by one.

* If both lateral neighbors have smaller height, flip the west and east dominoes on their common floor.
* If just one has smaller height, its side and the south side carry adjacent counterclockwise arrows, hence dominoes on different floors. The claim gives a crossing at the opposite northern vertex. Apply the trit.
* If neither is smaller, both northern vertices carry crossings. Flip them into two copies of the north edge. Then flip the south domino and the copy on its floor.

In each case the net change subtracts the counterclockwise unit circulation of the face. Even the last operation changes only this one height, since inserting two horizontal copies has zero signed flow. Repeat until there is no positive excess. Reverse all arrows and negate $g,H$, interchanging $P,Q$, to remove excessive negative magnitudes. Each step decreases the sum of absolute heights by one and the forced bounds continue to hold. We end with $H=P-Q$.

Given $g$, the height determines the actual signed flow uniquely. After cleanup each arrow specifies its floor by its direction and every empty site is a crossing. The final tiling is therefore independent of the starting point. Reversing one reduction and concatenating the two sequences proves connectivity. $\square$

## 4. Cuts in boxes of arbitrary height

Under the hypotheses of Theorem 4 a cut between the two selected floors, with the outward dominoes unchanged, is equivalent to two ordinary planar perfect matching tests. Necessity follows by restricting a cut tiling to its floors. Conversely the two matchings placed side by side give the target tiling, and Theorem 4 reaches it. This works in particular for arbitrary missing cells along one side. The following cases need no matching computation.

**Corollary 5.** Take any two consecutive full floors in a box and keep every domino leaving their union fixed. Suppose exactly two cells of these floors are occupied by such dominoes, at distinct boundary sites of $D$. A cut **between** the chosen floors is reachable if and only if one of the following holds.

* Both outward dominoes leave the same floor and $|D|$ is even.
* They leave different floors and $|D|$ is odd.

**Proof.** The parity requirements follow by counting the available cells on each floor. It suffices to tile those floors separately, since Theorem 2 connects the given tiling to that target.

In the first case the missing sites have opposite colors by tileability of the original two floors. An even-area rectangular grid has a Hamiltonian cycle. With an even number of rows, snake through all columns except the first and return along that column, exchanging axes if necessary. Removing two opposite colors splits the cycle into paths of even order, allowing empty paths. The other floor tiles intact.

In the second case each missing site has the majority color of $D$. This uses the surrounding box. Each outward domino removes one cell from the end of the rectangular prism on its side of the chosen pair. That prism is tiled on its remaining cells, so its original volume is odd and its missing cell has the majority color. Its odd height puts the majority color of the end face in the majority class of the prism. A snake through $D$ visits every site once, beginning and ending in the majority color. Removing any majority site leaves two even paths. This tiles each of the required floors. $\square$

**Corollary 6.** Suppose $D$ has even area. Consider the first two floors of a box of any height at least three. If all dominoes leaving them meet a single side of $D$ in alternating colors in boundary order, a cut at height one is reachable. This holds for any number of such dominoes. It also holds for exactly two on arbitrary sides.

**Proof.** For the one-side case the second floor can be tiled by restricting a Hamiltonian cycle of $D$ to the remaining sites. Its boundary sites occur in their cyclic order, up to reversal. Indeed a simple cycle drawn inside a rectangle cannot visit four boundary points in a crossing order, since the two disjoint arcs joining alternating points of the boundary would have to meet. Thus consecutive removed sites around the cycle have opposite colors, including the last and first, and every remaining interval has even order. The intact first floor tiles separately. Apply Theorem 1. The two-site case on arbitrary sides is Corollary 5. $\square$

In particular in a smallest disconnected box every component missing the straight tilings avoids these configurations at either end along **every** axis with even cross-sectional area, by [the induction on volume](../notes/PC4168.md#1-a-reduction-allowing-all-three-axes). The argument for the two floors fixes all outward dominoes. Arbitrary interior missing sites are outside its scope.

## 5. Cutting a whole side face

The forced height gives a cut in a different direction, even when there is no way to tile the two floors separately. Here a band of depth $d$ consists of the first $d$ rows counted from the south, through the full width $w$ of the base.

**Lemma 7.** In a two-floor band of width $w\ge2$ and depth $d\ge2$ with missing cells only on the north side, at most one per site, take $g=0$ on the other three sides and set
$$
b=\max_e |g(e)|.
$$
A cut separating the south row from the rest of this band is reachable if and only if $d>b$. In that case we can leave the first $d-b$ rows entirely tiled by crossings between the two floors. Always $b\le\lfloor w/2\rfloor$.

**Proof.** The values on the north edges are partial sums, up to sign, of the divergences along the north side, with initial and final sums zero. There are $w$ terms of magnitude at most one. To attain magnitude $b$ and return requires at least $2b$ terms.

Index site rows $0,\ldots,d-1$ from the south. The exterior squares to the north have row index $d-1$ when a unit face is indexed by its lower row. At any face with row index at most $d-1-b$, the distances to those exterior squares are at least $b$. Both forced magnitudes vanish. Thus in the tiling from Theorem 4 all grid edges incident to the first $d-b$ rows have zero flow. For $b>0$ none of these rows has missing cells. For $b=0$ all divergences vanish so there are no missing cells at all. Cleanup gives the claimed vertical pairs.

Conversely if $b\ge d$, take the south face directly below a north exterior square of magnitude $b$. Its height has magnitude at least $b-(d-1)>0$ in every tiling. Thus the corresponding south edge has nonzero flow. In a separated south row the projection is a circulation on a line, necessarily zero. This is a contradiction. $\square$

**Sharpness for a fixed boundary.** For each $d\ge2$ take width $2d$ and depth $d$. For $k=0,\ldots,d-1$ draw a path from $(k,d-1)$ down to $(k,k)$, across to $(2d-1-k,k)$, then up to $(2d-1-k,d-1)$. These disjoint paths cover the sites, with the innermost just one edge. Direct them from their left endpoints to their right endpoints. Use the floor specified by the direction and checkerboard color of each edge. This alternates floors along each path. At the endpoints remove the unused cells. All missing cells are on the north side, with the $d$ sources followed by the $d$ sinks. Thus $b=d$ and a cut along the south row is impossible with these missing cells fixed. The boundary can occur in a box by reflecting the two floors across their north edge and joining corresponding missing cells across the reflection plane. This example concerns the fixed boundary only.

**Theorem 8.** Consider a box of dimensions $w\times l\times 2h$, $w,l\ge2$. Pair floors $0,1$ then $2,3$ and so on. Suppose that in the first
$$
r=\lfloor w/2\rfloor+1
$$
rows from the south, no domino crosses **between different pairs** of floors, with $r\le l$. Then a cut separating the entire south face is reachable. No condition is imposed on what crosses the northern edge of this band.

More generally, for each pair choose its own depth $2\le d_j\le l$ with no domino from either of its two floors to another pair in those rows. At the northern edge of that band cancel aligned pairs of dominoes crossing the edge, by flips. Compute $b_j$ from the remaining single crossings of that edge, treating the cells occupied by them as missing on the north side. If $d_j>b_j$ for every pair then a cut is reachable. In fact the first $\min_j(d_j-b_j)$ rows can all be made vertical along the $2h$ direction.

**Proof.** Each cancellation uses the two floors of its own pair. If $d_j=l$ there are no northern crossings. Otherwise each remaining crossing at the northern edge of the band occupies one cell of its last row. Leave those dominoes fixed. In the band of this pair there are now only one-sided missing cells, with no double omissions. Apply Lemma 7 independently in every pair. The resulting south rows consist of inter-floor dominoes within their respective pairs, so no domino leaves the union of the south rows guaranteed by the minimum. When each $d_j=r$, Lemma 7 gives $b_j<r$ automatically. $\square$

In particular a clean band is required only near the chosen end. No pair of floors needs to be separated from its neighbors throughout the box.

### Detecting such a band after flips

There is an exact test for reaching the uniform band hypothesis by flips in planes containing the **row direction**. Read the rows from north to south as the levels of [the vertical-flip normal form](../notes/AXIS.md#1-a-normal-form-at-fixed-box-height), using the $w\times 2h$ rectangle as base. In this trace call an edge forbidden if it connects consecutive $2h$ coordinates $2i-1,2i$ for some $1\le i<h$. These are precisely the edges going from one floor pair to another.

**Corollary 9.** A south band of depth $r\le l$ without such crossings is attainable by these flips exactly when every forbidden event in the reduced trace has longest predecessor chain, including itself, of length at most $l-r$.

**Proof.** The earliest placement puts every event of depth $a$ in row $a-1$ counted from the north, proving sufficiency. In every representative the surviving occurrences are strictly ordered along each predecessor chain, so the ending event cannot occur any earlier. This proves necessity. $\square$

In a smallest disconnected box consider a component missing the straight tilings. For each even direction order the transverse dimensions so that $2\le w\le l$. Then $r=\lfloor w/2\rfloor+1\le l$. In **every** tiling of that component there must be a reduced chain of length at least
$$
l-\lfloor w/2\rfloor
$$
ending at an edge crossing between different pairs, reading from either end of the long direction. Otherwise Corollary 9 and Theorem 8 give a cut, contradicting volume induction. The two chains need not be the same. The argument does not yet force the requisite band in every component.
