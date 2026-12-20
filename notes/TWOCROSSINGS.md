# One trit at a minimum of two middle crossings

2026-12-20. Hand proof, no outside review. Run the programs from `code/twist/` with assertions enabled. `stress_paths4.py` needs `python-sat`. SAT results without certificates are evidence only.

**Result.** In an $a\times b\times4$ box, **P1 holds for every flip component with minimum $D=2$**, including those with cycles around the crossings. The argument for paths without cycles is in §§2–4. Section 5 deals with enclosing cycles. The case $D\ge4$ is open.

Use the notation of [MIDDLECUT](MIDDLECUT.md). Floors are numbered 0–3. The numbers of verticals in the middle gap and the two outer gaps combined are $D$ and $O$. For a flip component $C$ put $P(C)=\min_{t\in C}^{\rm lex}(D(t),-O(t))$. The one-trit conjecture of MIDDLECUT with the sign $-O$, called P1 here, asks for one trit edge from every positive-minimum component to one with smaller $P$. It would imply that every $a\times b\times4$ box is connected.

Choose a tiling attaining $P(C)$ and then minimizing the sum of the row numbers of the outer verticals. A walk with **at most one trit** ending at a strictly smaller pair proves the assertion. A walk without a trit would contradict the choice. All intermediate scores are unrestricted.

**Corollary.** Every tiling with two middle crossings reaches a split tiling. The lower slab has even volume, so $D$ is even. If the component minimum is already zero, flips suffice. Otherwise every improvement that keeps the minimum at two strictly increases the best $O$ there. This can happen only finitely often before the minimum drops to zero.

The middle crossings form an independent set $S$. In either slab an outer vertical is called a jewel. There are no doubled horizontal edges since they could be flipped to two jewels. Each projection therefore consists of disjoint simple paths pairing $S$ and simple cycles, with jewels elsewhere. Edges alternate between the exterior floor (0 or 3) and the inner floor (1 or 2). A path starts and ends on the exterior floor. By the empty-cycle lemma of [MIDDLECUT §4](MIDDLECUT.md#4-proved-partial-results) we can assume that every cycle encloses a crossing. When $D=2$ each slab has a single path. A cycle encloses that entire path, so the cycles in that slab are nested.

## 1. What the component graphs say

We kept **all** ties, with $y$ increasing along the second dimension. Counts in the last five columns are tilings. The first of those columns is removed by the empty-cycle lemma. Every enclosing example here has $D=2$. The last two columns have no cycles.

| Base | Positive components | All their tilings | Empty cycle | Two, no cycle | Enclosing | Four | Six |
|---|---:|---:|---:|---:|---:|---:|---:|
| 3×4 | 24 | 336 | 0 | 0 | 0 | 28 | 0 |
| 3×5 | 50 | 11,782 | 16 | 16 | 0 | 48 | 0 |
| 3×6 | 148 | 82,206 | 40 | 28 | 0 | 96 | 44 |
| 4×4 | 52 | 18,840 | 0 | 0 | 0 | 92 | 0 |
| 4×5 | 752 | 529,492 | 168 | 188 | 16 | 76 | 476 |

All **1,108** remaining extrema have an improving trit at the extremum itself. Of their 13,296 outgoing trits, 12,892 improve $P$. All 404 failures are on 4×5. The proof below permits setup flips. The stronger empirical bound counts flips after a direct trit to reach a strictly smaller pair.

| Class | 1 flip | 2 flips | 3 flips | 4 flips |
|---|---:|---:|---:|---:|
| Two, no cycle | 164 | 68 | 0 | 0 |
| Enclosing | 12 | 4 | 0 | 0 |
| Four or six | 858 | 0 | 0 | 2 |

`code/twist/paths4.jsonl` lists all 1,332 extrema. Each base has its own zero-based component numbers, ordered by the least partner array among positive components. Sites are $x+ay$. Each slab is a pair of lists of paths and cycles. Start on the exterior floor and alternate, including the closing edge of a cycle. Fill unused sites with jewels and join the endpoints across the middle. The arrays `good` and `bad` list each available trit as `[gap,old_vertical,new_vertical,tags,destination_D,optional_negative_O]`. A zero destination minimum already decides the comparison.

The tags concern the unit square of the trit. Orient both paths from the even endpoint. A shared site with different outgoing steps is a divergence (D), and one with different incoming steps a meeting (M). The square gets either tag if it touches such a site. Between consecutive shared sites along a lower path, close its arc with the subarc of the same upper path through those endpoints, in either order. The interiors of the two arcs are disjoint. Ignore retraced edges. L means the square center lies in one of these lenses. B means the square touches the rectangle boundary. Tags can overlap.

Every remaining start has some improving trit for each of D, M and B, possibly different trits. Only 1,000 have an improving L trit. On 4×5, component 26, the middle trit $10\to7$ has all four tags and leaves $P=(2,-12)$ unchanged. A separate traversal with the bitwise moves in `stress_cut4.py` counted 225 tilings on each side and confirmed both minima. The middle trit $10\to13$ reaches minimum zero. The proof checks the available sites separately in each slab, so it does not need a choice of lens or agreement on the order of shared sites.

## 2. Two elementary moves

**Move a step past two equal steps.** On successive path or cycle sites $a,b,c,d$ let the steps be $X,Y,Y$ with $X,Y$ perpendicular unit vectors. Suppose $e=a+Y$ and $f=a+2Y$ are jewels. The following four flips change the word to $Y,Y,X$.

1. Make the double $ef$ from its two jewels.
2. On the floor of $ab,cd$, replace $ef,cd$ by $ec,fd$.
3. On that floor replace $ab,ec$ by $ae,bc$.
4. Remove the double $bc$.

This also works in reverse. One step can cross **one** perpendicular step by a trit if the other corner of that square is a jewel. Both operations preserve the final number of jewels. Thus we can move the last step of $Y^kX$ to the front with $\lfloor k/2\rfloor$ four-flip operations and one trit if $k$ is odd, provided the intermediate sites along the new parallel segment are jewels.

**Shorten a U.** Take two successive turns in the same sense, with a straight run of length $l$ between them. Label the sites as follows, with $a_i=p_i+v$ for a perpendicular unit vector $v$.

~~~
a0   a1   ...   a(l-1)   al
 |                        |
p0---p1--- ... ---p(l-1)--pl
~~~

The occupied arc is $a_0,p_0,\ldots,p_l,a_l$. Call the U clear if all $a_1,\ldots,a_{l-1}$ are jewels of this slab. The rectangle contains these sites. The status of their cubes in the other slab is irrelevant.

For $l\ge3$ the four flips just given move the first leg two places along the run, leaving a clear U of length $l-2$. For $l=2$ a corner trit moves the first leg one place along. At $l=1$ flip the two legs on their common floor and remove the resulting doubled run. This gains two jewels at fixed $D$, using one trit for even $l$ and none for odd $l$. **This part works at every $D$.**

## 3. Why a lone path without cycles must be monotone or give a gain

A path is monotone if its length equals the Manhattan distance between its ends. A nonmonotone path has a U. Indeed successive horizontal runs separated by a vertical run have the same direction unless the intervening turns have the same sense, and likewise for vertical runs.

A **chord** is a unit grid edge between nonconsecutive sites of the path. If the inner row of a U is blocked by the path itself, joining a blocking site $a_i$ to $p_i$ gives a chord. Among all chords take one bounding a polygon of least area with its path subarc.

Here is a useful polygon observation. After suppressing straight vertices, a simple orthogonal polygon has four more convex than reflex corners, by total turning. If there are $r$ reflex corners, at most $2r$ sides have a reflex end. Thus at least four sides have both ends convex. Discard the side containing the closing chord and its two neighbors. Some convex-ended side remains. It and one unit of the boundary at either end form a U of actual path edges facing into the polygon.

If an intermediate site of the inner row is occupied, the unit normal from the run to it has open segment strictly inside the polygon. It gives another chord. When the site is on the boundary the corresponding subarc lies on the old subarc. When it is on one of the two tails, the tail from that site back to its attachment stays inside until the attachment. It cannot cross the subarc or pass through the interior of a unit grid edge. In both cases the new chord polygon lies in the old polygon with strictly smaller area, a contradiction. Thus the U is clear. If there was no chord, any U was already clear.

This argument shows that a simple nonmonotone path always has a U unblocked **by itself**. A different path could occupy its inner row. Section 5 explains why enclosing cycles cause no such difficulty for a lone path.

## 4. Two monotone paths with the same ends

Suppose there are no cycles. By §§2–3 we only need two monotone paths. Name their two step directions $X,Y$, with multiplicities $x<y$. The total length is odd, say $2h+1$, so $x\le h$. Zero steps of type $X$ are allowed. Number the steps from one.

In either word we may permute odd positions among themselves and even positions among themselves by flips. Indeed interchanging different letters at distance two is exactly the four-flip operation of §2, in one direction or the other. Its two required sites are free. A monotone path visits exactly one site at each distance from the start, and the replacement changes the two intermediate sites to different sites at those distances. All sites in the rectangle between the ends off this path are jewels in this slab.

Let $r$ be the number of $X$ steps in odd positions. If the two counts agree, sort identically by parity. If just one count is zero, move one of its even $X$ steps past the preceding $Y$ by a trit. Its new count is one. Again equal counts allow identical sorting.

Otherwise write the counts as $1\le r<t\le x$. Put the $X$ steps as early as possible within each parity for the first word and as late as possible for the second. **The two new paths have disjoint interiors.** For a proper nonempty prefix of length $j$, put $e=\lfloor j/2\rfloor$ and $o=\lceil j/2\rceil$. The first word has
$$
\min(o,r)+\min(e,x-r)\ \ge\ \min(x,e+1)
$$
copies of $X$ in the prefix. Both parity classes have at least one $X$. If only one class has been exhausted it contributes at least one and the other contributes at least $e$. In the second word the complementary suffix has
$$
\min(h+1-o,t)+\min(h-e,x-t)\ \ge\ \min(x,h+1-o)
$$
copies. For odd $j$ the two suffix capacities agree. For even $j$ the odd capacity is one larger and $t\ge1$. Both lower bounds are positive and their sum exceeds $x$, since before truncation the sum is at least $h+1$. Thus at every internal time the first path has made strictly more $X$ steps.

Now use [path cancellation](MIDDLECUT.md#4-proved-partial-results). For each inner edge of the first path, the other slab has that same inner edge or has jewels at both sites. In the latter case make the double. Flip each pair of common inner edges into middle crossings. Every site of the first path is now a crossing. Flip the crossings out in pairs on the exterior-edge positions of that path. This removes the two original crossings, with temporary increases allowed.

The same proof applies at any $D$ to a shared pair of endpoints with monotone paths if their entire endpoint rectangle contains no other projected paths or cycles in either slab. For the two-crossing case this completes the proof without cycles.

## 5. Enclosing cycles at $D=2$

Work wholly in one slab with a cycle. Assume there is no clear U anywhere in it, since otherwise §2 finishes. The only path runs between the two crossings. All cycles enclose it. Let $K$ be the innermost.

### 5.1. The shape of $K$

**No exterior chords.** For any of the cycles, a unit chord with open segment exterior cuts off a polygon on the outside. To see this, add the chord to the cycle. There are two bounded faces, the old interior and the new exterior pocket. The pocket is bounded by the chord and one boundary arc. It contains no other projected component. Nothing can cross its boundary, the path lies inside the old cycle, and every other cycle must enclose that path. Nor can the complementary arc of the old cycle run inside the pocket, since it is incident to the old interior.

Choose a smallest such pocket on this cycle. The polygon observation of §3 gives a U facing into the pocket, missing the chord and made of actual cycle edges. Any blocker would be on the boundary arc and cut off a smaller exterior pocket. This contradicts the absence of clear U's.

**No interior chord of $K$.** Such a chord separates its interior into two polygons. The path cannot cross the unit chord, so one polygon has no path. It contains no cycle by innermost choice. A smallest such empty polygon gives exactly the same contradiction. In particular any two neighboring sites on $K$ are consecutive.

**No exterior U on any cycle.** An exterior U has two reflex ends, with its inner row on the exterior side of the straight run. Choose a shortest such U among all cycles. Each occupied intermediate site on that row belongs to a strictly larger enclosing cycle. It cannot belong to the same cycle by the exterior chord argument. The open unit normal to the site starts outside and cannot cross any cycle.

Follow the edges of a blocking cycle along that row, taking a maximal connected segment there. Neither end can continue toward the original run, whose sites are already occupied. Neither can reach the two legs, which are on a different cycle. Degree two forces the ends to turn away from the run, so a single isolated site is impossible. This makes a strictly shorter U on the blocking cycle. It faces the exterior of that cycle, since the original run is inside it and the intervening unit normal contains no grid vertex. This contradicts shortest choice.

The same argument applies if a U on the path, unblocked by itself, is blocked by a cycle. The row segment would produce an exterior U. The self-blocking test of §3 still applies because it concerns just the path as a set of sites. Hence **the path is monotone**.

**Four extreme sides.** The boundary of $K$ has no successive reflex corners. Consequently exactly four sides have two convex ends, by the count in §3. A side on each of the four extreme coordinate lines is of this kind. Each is unique. Between these sides the turns alternate, so the four connecting arcs are coordinate-monotone. In particular horizontal and vertical lines cut the closed polygon in intervals and the open interior in intervals when nonempty. One can also see this by tracing the two boundary chains between the bottom and top sides. Each is nondecreasing in height, with the horizontal parts at a given height on the boundary ends of that row. The same holds with axes exchanged.

Each extreme side must have the path one lattice step inward somewhere along it. Otherwise its U is clear, since a blocker on $K$ would be an interior chord, and there is no other component inside $K$. By monotonicity the path's bounding rectangle is the endpoint rectangle. Thus the bounding rectangle of $K$ is exactly one unit farther out on each side.

### 5.2. The corner calculation

Translate and reflect so that the path goes from $s=(0,0)$ to $t=(x,y)$ with $x,y\ge0$, in east and north steps $E,N$. The southwest corner of $K$ is $A=(-1,-1)$. Indeed the south and west neighbors of $s$ must be boundary sites by tightness. At $(0,-1)$ the boundary cannot turn north into $s$ or go farther south, forcing the edge to $A$. Similarly at $(-1,0)$. The northeast corner is $(x+1,y+1)$ by the same argument.

Write $F$ for the exterior floor and $I$ for the inner floor. Exchange the axes if necessary so that the east edge from $A$ is on $I$, the north edge on $F$. The arc of $K$ starting east from $A$ and ending at the northeast corner uses only east and north steps, by the four extreme sides above. Its last direction is north.

Trace that arc and the path together. At stage $i$, put $P=(i,i)$, $B=P-N$, $R=P+E$, $b=B+E$, $H=P+N$, $Q=R+N$. The diagram shows sites, with the two edges known at entry marked.

~~~
              H       Q
              .       .
      P-E     P       R
       | F
      B-E     B---F---b
~~~

At entry the path is at $P$ after $2i$ steps and has a next edge on $F$ (its length is odd). The cycle has reached $B$ by an $I$ edge and then goes to $b$ on $F$, since north of $B$ is the path. The $F$ edge at the left in the diagram is present. For $i=0$ it is the north edge at $A$, and for $i>0$ it is the preceding north step of the path. At $i=0$ the incoming cycle edge is $(B-E)B$. At $i>0$ the incoming path edge $(P-E)P$ is on $I$.

**Case 1. $R$ is off $K$.** It is interior, since it neighbors the interior site $P$. The path has an east step left, since otherwise $x=i$ and $R$ is on the extreme line $x+1$. Bring its first remaining east step to the front by §2. If it follows $k$ north steps, the new vertical segment runs from $R$ to $R+kN$. Both ends are interior, the latter on the old path. All required sites below that latter end are strictly interior by the interval property and off the path by monotonicity. Thus they are jewels. This uses at most one trit.

Flip the two $F$ edges $PR,Bb$ to $PB,Rb$. Flip $PB$ with $(P-E)(B-E)$, producing the two horizontal edges on the left square. One is doubled, the bottom edge for $i=0$ and the top edge otherwise. Remove it.

**Case 2. $R$ is on $K$.** It is the next site after $b$ by chordlessness, with $bR$ on $I$. The path must step from $P$ to $H$ on $F$.

* If $Q$ is on the path, it immediately follows $H$ by monotonicity. The cycle now at $R$ has to go east, since $Q$ is occupied. This is precisely the entry configuration for $i+1$, with new $P=Q$ and new $B=R$.
* Otherwise bring the next north step of the cycle forward to start at $R$. There is one since $H$ is interior and the arc ends above it. If $Q$ is on $K$, it already follows $R$ by chordlessness. Otherwise $Q$ is interior as a neighbor of $H$. If the north step follows $k$ east steps, the required sites are $Q,\ldots,Q+(k-1)E$. They are interior up to the first arrival of the southeast boundary arc at that row. Indeed $H$ lies in the open row interval and the first point of that arc on the row, $Q+kE$, is its right endpoint. The path does not use the intervening sites, since from $H$ it goes north or ends. They are jewels. Again §2 costs at most one trit.

Now $PH,RQ$ are on $F$. Flip them to $PR,HQ$, and flip $PR,Bb$ as above. This doubles $bR$. Remove it.

Each continuation consumes two steps of a finite path without spending a trit. Either exit increases $O$ by two at fixed $D$. Together with §§2–4 and the empty-cycle lemma this proves P1 at minimum two.

## 6. Four or more crossings

There is a useful restriction on a slab with no clear U. If there is a U, **every shortest U in that slab has a crossing on its inner row**. Otherwise consider any occupied segment there, following horizontal edges in the diagram of §2. An edge linking it to either foot makes a length-one U, already clear. Its intermediate sites cannot link to the run. Without a crossing they all have degree two, so both ends of the segment turn away and give a strictly shorter U. If there is no U at all, every path is monotone and there are no cycles.

Among the 860 remaining extrema with at least four crossings, 464 have a clear U in at least one slab. In 372 both slabs consist entirely of monotone paths. In 20 one slab has only monotone paths and the other has U's but none clear. In four both have U's and none clear. These are counts of tilings.

Two obstructions occur in the actual list.

* On 3×6, component 37, an upper path runs $2,1,0,3,6,9,10,13$. Its U along $0,3,6,9$ faces sites 4 and 7 of another path. Site 4 is a crossing. The blocker can **end**, so the shorter-U argument stops.
* On 3×5, component 17, the lower pairs are $(6,13),(8,1)$ and the upper pairs are $(6,1),(8,13)$. All four paths are monotone. No pair can be sorted against its counterpart. Even when pairings agree, a different strand may occupy a needed site of the endpoint rectangle.

For the second example the lower trit moving the jewel from 2 to 4 leaves jewels at 3 and 4. Flip them to a double, then flip the common inner edge $3,4$ into crossings. Remove the crossing pairs $1,4$ and $3,6$. This lowers $D$ from four to two. Its floor reversal accounts for the other four-flip start. More generally a trit that exposes two interior sites of a three-edge grid path between crossings suffices whenever their edge can be made common on the two inner floors using only pairs of outer jewels. The common edge need not follow the original pairing.

## 7. Reproduction and checks

Run from `code/twist/` with Python and assertions enabled.

* `python -B paths4.py` writes the list. The profile algorithm of [MIDDLECUT §2](MIDDLECUT.md#2-exhaustive-graphs) supplies one representative, weight and minimum per component. From each positive representative the program traverses the whole component by square flips with `landscape.py`, verifying disjointness, least representative, size and the first two scores. It takes all ties in the third. Total tiling counts match `count.py`. The component/edge counts agree with MIDDLECUT (37/52, 57/68, 157/232, 93/166, 769/2020). A trit landing outside the union of the complete positive components must have destination minimum zero. The enclosure test counts crossings of a ray to the right, treating the ray as just above the chosen site.
* `python -B replay_paths4.py` rebuilds the tilings, checks partners, scores, projections and trit locations, tests the shortest-U restriction, and replays the two-crossing construction on the 248 remaining two-crossing extrema. Breadth-first search from **all** direct trits through four flips gives the depth table independently of the destination labels. It does not independently prove the profile enumeration complete.
* `python -B check_paths4.py` lists all simple oriented paths from even sites to nonadjacent odd sites, pruning three sides of a square because they already give a two-flip gain. It pairs paths with the same ordered ends, fills the rest with jewels and performs the actual prescribed moves using `landscape.moves`. It passed 18, 769, 3,894, 21,234, 6,632 and 75,731 ordered pairs on 2×3 and the five tabulated bases in order. Both equalization and disjointness occurred, with and without a trit. `python -B check_paths4.py 6 6` checks geometry alone on 870,468 individual paths. Of these 3,152 were monotone. The rest had a clear U of length 2, 3, 4 or 5 (593,284, 195,384, 62,544 and 16,104 respectively).
* `python -B check_rings4.py` enumerates one simple cycle and one path strictly inside it, with the same pruning and endpoints. Start the cycle at its least numbered site and take the east edge first, then test both floor assignments. Both are needed. Reflect the slab to form a genuine tiling and change only the lower slab. The prescribed gain passed on 40, 320, 944, 8,998 and 115,552 slabs for 4×5, 4×6, 5×5, 5×6 and 6×6. On 6×6 there were 112,256 clear-U cases and 3,296 corner cases. Both exits and up to two continuations occurred. The proof of §5 does not use a bound on the number of continuations.
* `python -B stress_paths4.py` uses the existing SAT generator on 6×6×4. **Uncertified SAT sample only.** Take the first 300 models with a bound of one available flip and the first 300 with a bound of two. Keep exact degree, skip members of already completed components and stop a traversal above 10,000 states. Check all flip neighbors by two move generators on completed components. From one chosen extremum of each positive component, search after a trit and replay the exit. No SAT completeness claim enters a proof.

| Bound | Lower degree | Duplicate | Traversal capped | Complete, split | Complete, positive | Positive exits found |
|---|---:|---:|---:|---:|---:|---:|
| 1 | 40 | 13 | 152 | 0 | 95 | 95 |
| 2 | 59 | 5 | 211 | 1 | 24 | 24 |

The 119 distinct completed positive components included 13 selected extrema with two crossings and no cycles. There were 109 exits with one flip after the trit and ten with two. The 363 capped seed traversals are unresolved by this test and need not represent distinct components.

## 8. Status

The hand arguments have no outside review or formal verification. Two nested cycles around nonadjacent endpoints cannot occur within 6×6, since they require two lattice steps of margin on all four sides, so the exterior-U argument across successive enclosing cycles is checked by hand only. The small searches do not bound the number of slides in general. The cases $D\ge4$ and the connectivity of $6\times6\times4$ are open.
