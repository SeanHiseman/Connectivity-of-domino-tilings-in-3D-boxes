# How many trits does the middle cut cost?

2026-12-19. Hand arguments, no outside review. Run the programs from `code/twist/` with assertions enabled. `sat_cut4.py` and `stress_cut4.py` need `python-sat`. SAT results without certificates are evidence only.

**The reduction.** Number the floors of an $a\times b\times4$ box 0–3 and let $D$ count the verticals from floor 1 to floor 2. A tiling with $D=0$ consists of two independent two-floor slabs. Two-floor boxes are connected, so all such tilings form one class. Hence the box is connected if and only if every tiling reaches $D=0$. This is the cut reduction of [PC4168.md](PC4168.md) for one fixed plane.

**No fixed number of trits suffices.** For a flip component $C$ let $m(C)=\min_C D$. Even with unlimited flips, no fixed number of trits strictly lowers every positive minimum. Already in $2\times7\times4$ four components need three trits. In $2\times4n\times4$ the examples below need exactly $2n$. They have a side of length two and are connected to a split tiling, so they do not bear on the box problem itself.

**A conjecture that survives every test.** Let $O$ count the verticals from floor 0 to 1 or from 2 to 3 combined, and $Y$ the sum of the $y$ coordinates of the $D$ crossings. Write
$$
P(C)=\min_{t\in C}^{\rm lex}(D(t),-O(t)).
$$
Every positive-minimum component tested had a **single trit edge** to a component with smaller $P$. The same passed separately with $+O$ and with $Y$ in place of $-O$. These may be different edges. The three conjectures are open. The sign $-O$ has a partial proof in §4. Any one would suffice by finite descent and the two independent two-floor slabs at $D=0$.

## 1. A family with exact unbounded distance

Use coordinates $(x,y,z)$ of lengths $(2,b,4)$ with $b\ge3$, starting at zero. Look along $x$, so the projected sites are $(y,z)$ and a domino along $x$ is a jewel. A simple cycle of sites becomes a tiling on its columns by taking successive edges alternately at $x=0,1$. Put jewels everywhere off the cycle.

Begin with the perimeter of the two-row ladder $z=1,2$. Walk from $(0,1)$ in increasing $y$ on row 1, cross at the far end, return on row 2 and cross back. Add detours as follows.

* For $1\le c\le b-2$ with $c\equiv1\bmod4$, replace $(c,1)$ along the walk by $(c-1,0),(c,0),(c+1,0)$.
* For $1\le c\le b-2$ with $c\equiv2\bmod4$, replace $(c,2)$ on the return by $(c+1,3),(c,3),(c-1,3)$.

The spanning intervals in either row are disjoint. The two rows use disjoint pairs of levels. This gives a simple even cycle. Use $x=0$ on the first edge. The two end crossings are the only middle verticals.

For $b=7$, read the four floors left to right, $x$ across each pair, $y$ down. The symbols `><` and `v^` point to partners, and plus and minus go up and down a floor.

~~~text
+v -+ v- ><
v^ >< ^+ v-
^+ v- >< ^v
>< ^v +v -^
+v -^ v^ ><
v^ >< ^v ><
^+ +- -^ ><
~~~

**Claim.** Put $k=\#\{1\le c\le b-2:c\bmod4\in\{1,2\}\}$. The component has $m=2$, and the shortest distance to any component of smaller minimum is $k$ trit edges. In particular $b=4n-1$ gives $2n-1$, and $b=4n$ gives $2n$.

**The invariant.** At each site let $B,T$ be the steps to the partners on $x=0,1$ in $(y,z)$ coordinates, zero at a jewel. Set $W=\tfrac14\sum\det(B,T)$. This is the [two-floor formula](FUNNEL.md) in cyclically rotated coordinates. Here is a local verification.

* Turning a double into two jewels or back contributes zero on both sides. For a square flip on $x=0$, put the corners in order southwest, southeast, northeast, northwest. In changing horizontal to vertical in this diagram, the four changes of $B$ are $(-1,1),(1,1),(1,-1),(-1,-1)$. With exterior partners on $x=1$ their determinants against $T$ are respectively $1,-1,1,-1$. An internal partner pair reverses the two corresponding signs, which were opposite. Thus the sum stays zero. Exchanging floors negates the formula.
* At a bend $p$ put $u=B(p), v=T(p)$, $r=p+u,s=p+v,q=p+u+v$. A trit with a jewel at $q$ changes $W$ by $-\det(u,v)$. Indeed the numerator changes by $-2\det(u,v)$ at $p,q$ together and by $-\det(u,v)$ at each of $r,s$, since $T(r)\in\{u,-v\}$ and $B(s)\in\{v,-u\}$.
* At $D=0$ the projection on each side is confined to a two-row ladder. After removing doubles it consists of jewels and disjoint simple cycles. Every such cycle is the perimeter of an interval of the ladder. Across each internal column cut the cycle must use both available edges, so only the ends can have rungs. Flip the two edges along the rows incident with one end rung, which lie on the other $x$ floor. Remove the doubled rung. Repeat down to the last square, where flipping the two rungs leaves doubles. This reduces to jewels, so $W=0$.

**Sharpness and sign.** In a detour write $z=1$ or $2$, $h=0$ or $3$ respectively. Set $p=(c-1,h),r=(c,h),s=(c-1,z),q=(c,z)$. The site $q$ is a jewel. Do the bend trit just described. Now flip $qr$ and the parallel edge in column $c+1$ on the same $x$ floor, then remove the double on row $h$. This replaces the detour by the straight segment. It does not touch the other detours or change $D$.

In the original cycle an edge in traversal order starts at odd $y+z$ exactly when it lies on $x=0$. On row 0 the edge $pr$ starts at even $p$ and lies on $x=1$. On row 3 it is traversed from odd $r$ and lies on $x=0$. Thus $(B(p),T(p))$ is $((0,1),(1,0))$ below and $((1,0),(0,-1))$ above. Every trit raises $W$ by one. After all $k$ trits the ladder reduces by flips as above. Hence the starting value is $-k$ and at least $k$ trits are necessary to split, regardless of intermediate increases in $D$.

The first two floors have even volume, so $D$ is always even. As $k>0$, flips cannot reach zero, proving $m=2$ and the claim. For the literal **exactly two** formulation there is already a parity failure at $b=3$. Starting at $W=-1$, two trits cannot end at zero. The examples at $b\ge7$ obstruct **at most two** as well.

**Two checks.** `python zigzag.py` uses only coordinates, partner directions and induced cycles. It checks 34 possible untouched-floor assignments on a square and 32 directed bend cases, then constructs and verifies every step for $3\le b\le32$. `python check_cut4.py` takes the same certificates as data, replays them with `landscape.py`, uses its shade sum along $z$, and locates each initial tiling in the independently computed full component graph. For $b=3,\ldots,12$ the respective component sizes are
$$
5,\ 1,\ 32,\ 926,\ 25,\ 2,\ 108,\ 4411,\ 80,\ 4
$$
and the graph distances are $1,2,2,2,3,4,4,4,5,6$. The proof for arbitrary length uses no search.

## 2. Exhaustive graphs

Run `python -B cut4.py a b`, appending `brute` for the comparison. Keep assertions on throughout. An edge is one trit between flip components. Distances allow arbitrary flips before, between and after trits. The last column counts components by shortest distance $1,2,\ldots$ to a strict decrease of $m$. A dash means no component has positive minimum.

| Base | Tilings | Components | Edges | Positive components by distance |
|---|---:|---:|---:|---|
| 2×1 | 5 | 1 | 0 | — |
| 2×2 | 121 | 1 | 0 | — |
| 2×3 | 1,845 | 5 | 4 | 4 |
| 2×4 | 32,000 | 9 | 8 | 4, 4 |
| 2×5 | 535,229 | 9 | 8 | 4, 4 |
| 2×6 | 9,049,169 | 17 | 24 | 12, 4 |
| 2×7 | 152,526,845 | 37 | 60 | 28, 4, 4 |
| 2×8 | 2,573,281,769 | 49 | 80 | 28, 12, 4, 4 |
| 2×9 | 43,402,320,448 | 65 | 128 | 44, 12, 4, 4 |
| 2×10 | 732,106,008,249 | 129 | 304 | 108, 12, 4, 4 |
| 2×11 | 12,348,802,743,437 | 213 | 516 | 172, 28, 4, 4, 4 |
| 2×12 | 208,295,014,563,521 | 281 | 728 | 220, 44, 4, 4, 4, 4 |
| 3×3 | 117,805 | 5 | 4 | — |
| 3×4 | 10,885,344 | 37 | 52 | 24 |
| 3×5 | 858,626,465 | 57 | 68 | 50 |
| 3×6 | 72,926,048,233 | 157 | 232 | 148 |
| 4×4 | 5,051,532,105 | 93 | 166 | 34, 18 |
| 4×5 | 2,132,137,503,232 | 769 | 2,020 | 736, 16 |

All three one-trit tie-break tests passed on **1,830** positive components. For the row test the coordinate is along the second displayed dimension. We did not require that the trit itself start or end at an extremizer.

**Method.** Assign each black cube its white partner in $(y,x,z)$ order of black cubes. Prune by exact suffix feasibility on used whites, dropping a branch as soon as a white cube has missed its last possible partner. Group prefixes by flip connectivity with the used set fixed. Extending a group by a fixed unused neighbor preserves its connectivity, and every member has the same possible extensions.

Record each square or chordless cube hexagon as the two ordered partner choices on its black vertices. Start a pair of children at the first differing assignment from the same parent. For every intervening black vertex extend both sides by the same choice, except at listed differences where the specified pair is required. Keep the ordered pair of component IDs and the remaining requirements. These records mean **existence** of a witnessing pair of prefixes. A common extension and each specified extension are valid for every witness with those used sets. Merging IDs therefore preserves the meaning. Conversely, restricting any completed move to its prefixes follows exactly this process.

At the last difference union square endpoints and keep hexagon endpoints as trit edges, still extending them by common choices. Prefix weights add under union, the minimum of $D$ propagates by adding the new crossing indicator, and each tie-break extremum is taken separately among children attaining that minimum. All these edge costs are additive. At the end use breadth-first search from all strictly better components for each score. Test exactly two by taking the neighbors of neighbors separately.

Every total matched `count.py`. On $2\times3$ and $3\times3$ the complete graph, components identified by least partner array, weights, minima and all three secondary optima matched direct enumeration with `landscape.tilings` and `landscape.moves`. The $4^3$ run reproduced the component sizes by absolute twist in [Milet, Table 4.1](https://arxiv.org/abs/1503.04617). The 18 starts requiring two trits have $m=4$ and comprise 16 singletons and two size-four components. The rerun of `check_z_four.py` on the `z1.py` representatives agrees for the eight shifted zero singletons.

## 3. Stress test on $6\times6\times4$

**Uncertified SAT evidence only.** Run `python -B sat_cut4.py` first, then `python -B stress_cut4.py`. The SAT variables are edges. Require exactly one incident edge per cube and at least one middle vertical. Forbid each pair of dominoes giving a flip. In the optional positive seed bound each such pair implies a fresh flag and a sequential counter bounds the flags. Block the selected matching after each model. There is no twist or trit filter. The sets matched brute force for bounds zero and one on $2\times3$ (0 and 10 seeds), $2\times4$ (4 and 4), $3\times3$ (0 and 0).

On the open box use **zero** flips. The solver reported exhaustion after 27,616 seeds. Each decoded matching was checked for $D>0$ and absence of flips, so each starting component is exactly one tiling. The returned set was closed under the eight square symmetries and floor reversal. There were 1,766 orbits.

| $D$ | SAT seeds, uncertified | Orbits | One-trit paths found | Two-trit paths found |
|---:|---:|---:|---:|---:|
| 2 | 864 | 54 | 4 | 50 |
| 4 | 6,620 | 437 | 2 | 435 |
| 6 | 15,488 | 968 | 21 | 947 |
| 8 | 3,568 | 239 | 8 | 231 |
| 10 | 1,040 | 65 | 2 | 63 |
| 12 | 36 | 3 | 1 | 2 |

The last columns record **witness lengths**. Shorter paths may exist. The best-first search allows two trits, favors aligned middle horizontals in its first trials, then varies the weights on vertical counts and alignment. Each trial expands at most 2,000 states. Every orbit produced an actual path to lower $D$, replayed step by step with `landscape.moves`. A cutoff without a witness would count as unknown. The bitwise flip and trit generators were also compared on every tiling of $2\times3$, $2\times4$, $3\times3$, the 37 representatives of $3\times4$ and the 12 zero singletons from `z1.py`.

For the three tie-breaks a separate search uses only `landscape.moves`. From all first trits it explores flips until finding improvements for each objective or passing 50,000 discovered tilings. It found every improvement, including both signs of both row coordinates for symmetry transport. The seeds are exact singletons. We did not exhaust the large destination components, test non-singleton starts in this box or certify SAT completeness.

## 4. Proved partial results

**Maximizing outer verticals on an arbitrary base.** Take a minimizer of $(D,-O)$ in a component with $m>0$. Among these minimize the sum of row numbers of all outer verticals. Let $S$ be the middle crossing sites. They are independent, since a pair of adjacent middle crossings could flip out. In either two-floor slab there is no double, since removing one would increase $O$ at fixed $D$. Project that slab. Away from outer jewels the result consists of simple closed cycles and simple paths with endpoints $S$. Each endpoint has degree one, with its only horizontal edge on the exterior floor.

**Lemma.** If either projection has a cycle enclosing no site of $S$, a single trit leads to a component with strictly smaller $(D,-O)$ minimum.

Choose an innermost such cycle. A path inside would have to end inside, since there are no intersections with the cycle. Any cycle inside would again enclose no site of $S$. Thus every strictly interior lattice site is an outer jewel. Use the indicator of this single polygon's interior on faces. Choose its lowest, then leftmost interior face, and use [EXCURSION §§1–2](EXCURSION.md) with this polygon alone. For clarity, the needed facts are local to its interior and boundary.

~~~text
s ---- q ---- b
|  f   |  g   |
p ---- r ---- a
~~~

The west and south sides of $f$ lie on the cycle. An exposed north or east side gives opposite edges on the same floor, hence a flip and double removal. Otherwise the south edge of $g$ continues the boundary, and if the face above $g$ is outside, its north edge gives the setup flip of §1. The remaining case places $q$ strictly inside. It is a jewel, so the corner trit cuts off $f$ and makes $g$ the next corner. This replaces the arc through $p$ by the arc through the previously interior site $q$, preserving simplicity and introducing no holes. All used sites lie on or inside the old polygon.

A flip gain at the first corner contradicts the extremal choice. Two consecutive jewel corners would allow the four flips of §2 of EXCURSION.md, restoring $O$ and lowering the outer row sum by two. All those flips take place inside the same slab. Consequently one trit and at most three flips increase $O$ by two with $D$ fixed. This proves the lemma.

`check_cut4.py` enumerates lower slabs with nonempty independent holes and no doubles, reflecting in the middle plane to obtain actual tilings. The other slab does not participate. It detects enclosed holes by ray parity. Among starts with at least one qualifying cycle it first tries up to four flips improving $(-O,\text{outer row sum})$, then one trit and at most three flips gaining two. Counts are by first successful test.

| Base | Slabs | 2 flips | 3 flips | 4 flips | Trit + 2 flips | Qualifying starts without a witness |
|---|---:|---:|---:|---:|---:|---:|
| 3×4 | 976 | 320 | 0 | 0 | 0 | 0 |
| 3×5 | 8,184 | 3,292 | 4 | 6 | 14 | 0 |
| 3×6 | 70,452 | 32,812 | 20 | 68 | 88 | 0 |
| 4×4 | 20,484 | 8,320 | 28 | 4 | 24 | 0 |

**A width-two theorem.** On $2\times b\times4$ let $X$ count dominoes along $x$. From any component with $m>0$ one trit reaches a component with strictly smaller lexicographic minimum of $(D,O,-X)$. Here $O$ is *minimized*. The extra $-X$ term matters to this proof.

Take a minimizer and project along $x$ as in §1. There is no double. Removing one would reduce $D$ or $O$ or increase $X$. A cycle confined to the middle ladder would disappear by the ladder flips of §1, reducing $D$ without affecting anything outside the cycle. The same excludes a nested cycle, since an inner polygon must lie strictly between rows 0 and 3. Thus there is no nesting. There is a cycle since $D>0$, and some cycle must use row 0 or row 3.

Choose such an outer row and orient the diagram with it at the bottom. Among minimizing tilings using that row for an outer-gap edge, minimize the sum of distances of the $X$ jewels from that row. The projection has heights of absolute value at most one. Choose the sign with an interior face incident to the bottom row at height one. Its first highest face is in that row. The corner argument applies with $y$ across the page and $z$ (possibly reversed) up it.

Both corners and all comparison moves are contained in the bottom two rows of the diagram. They keep $D$ fixed. The trit keeps $O$ fixed. For a flip gain the north-side case creates two outer edges and removes two, the east-side case removes two, and the three-flip case creates then removes two. Each gains two $X$ jewels. The four-flip replacement of two trits preserves the number of outer edges on that side and moves two jewels one row toward the bottom. Thus it respects the chosen row condition and contradicts the last minimization. The first corner cannot give a flip gain. The next one after a trit must do so, proving the assertion. No estimate on the number of these steps independent of $b$ follows.

The original `check_z_rect2.py b 4` replay passed for $b=2,\ldots,5$. The separate test in `check_cut4.py` computed all minimizing starts with the indicated row choice, counting each allowed orientation. It suffices to enumerate the double-free members since every double improves a primary objective upon removal. All 4, 16 and 28 choices for $b=3,4,5$ respectively had a trit and two flips in the stated band.

**Path cancellation.** Consider one path in the lower slab, with sites $p_0,\dots,p_{2r+1}$. Its first and last edges are on floor 0. Suppose each inner edge $p_{2i-1}p_{2i}$ on floor 1 is either present on floor 2 or has two upper outer jewels at its ends. In the latter case flip the jewels into a double. Now flip the common edges on floors 1 and 2 into middle crossings. Their supports are disjoint. Every site of the path has a crossing, so flip the crossings out in pairs $p_{2i},p_{2i+1}$. The net change of $D$ is $-2$, contradicting minimality. This argument allows a temporary increase of $2r$.

The cancellation test in `check_cut4.py` scanned every tiling with exactly two nonadjacent crossings on $2\times3$, $2\times4$ and $3\times3$. It replayed the construction whenever its hypothesis held for the lower path, respectively 52, 1,064 and 5,320 times.

## 5. Status

The hand arguments have no outside review or formal verification. The graph program uses the same square and hexagon lists as its small brute-force comparison. The coordinate checker for §1 is separate, and `review_cut4.py` checks the printed $b=7$ tiling, the twist of split tilings and the conjecture on small boxes using only `landscape.py`. The computational tables are finite checks, and the SAT exhaustion claim is uncertified. The conjecture of the introduction is open. It would imply that every $a\times b\times4$ box is connected.
