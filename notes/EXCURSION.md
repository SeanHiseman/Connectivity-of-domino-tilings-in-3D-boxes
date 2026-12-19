# A single excursion raises the best vertical count in two floors

2026-12-19. Hand proof, no outside review. Run the programs from `code/twist/`.

**Theorem (Z+).** Let $C$ be a flip component of twist zero in an $a\times b\times2$ box, excluding the component of the all-vertical tiling $T_0$. Write $M(C)=\max_{t\in C}V(t)$, where $V$ counts vertical dominoes. There is a walk of flip components
$$
C \xrightarrow{\text{trit}} C' \xrightarrow{\text{trit}} C'',
\qquad \operatorname{Tw}(C')=\pm1,\quad \operatorname{Tw}(C'')=0,
\qquad M(C'')\ge M(C')\ge M(C)+2.
$$
Arbitrary flips inside a component are allowed. Consequently **Z1 holds**. All twist-zero tilings reach $T_0$ within $[-1,1]$.

The strict gain occurs in the middle component. The key is a choice among maximizers. Minimize the sum of the row numbers of their vertical dominoes. Two neighbouring jewels that would allow a second trit can instead move down together by flips alone.

## 1. A corner of a highest face

Call a vertical domino a jewel. A doubled edge consists of the same horizontal edge on both floors. A vertical-plane flip replaces it by two jewels. Thus a maximizer has no doubles.

Project the horizontal dominoes, orienting each from an even cube to an odd cube. Away from jewels there is one incoming and one outgoing arrow. In the absence of doubles we get disjoint simple lattice cycles. Give faces their total winding $h$, zero on the exterior. Across an arrow the face on its left is one higher than the one on its right. Locally at a site the four heights either coincide (a jewel) or take two consecutive values in two contiguous sectors (a path through the site). These facts also follow by summing the oriented interiors of the cycles. In particular all heights zero means there are no horizontal edges.

Suppose there is a cycle. Choose a sign of the height having positive maximum $m$ and keep it fixed. Equivalently reverse all arrows if necessary. Take the lowest row of faces attaining $m$, then its leftmost face $f$. Use the labels
~~~
s ---- q ---- b
|  f   |  g   |
p ---- r ---- a
~~~
Here $p$ is the southwest site of $f$. The sites $a,b$ are needed only if the face $g$ immediately east of $f$ also attains $m$. In this diagram $a,b$ are local site names. All faces outside the rectangle have height zero.

The faces west and south of $f$ have height $m-1$. Thus $pr,ps$ are occupied on distinct floors, called $H,K$ respectively. Opposite occupied sides of $f$ lie on the same floor whenever the arrows follow its boundary coherently. Indeed their initial sites have the same parity. This rule still holds if all arrows were reversed.

**Corner lemma.** Either at most three flips add two jewels without removing any, or $q$ is a jewel. In the latter case a trit moves it to $p$ and the new first face at height $m$ is $g$.

* If the north neighbour of $f$ is lower, flip $pr,sq$ on $H$, doubling $ps$. If the east neighbour is lower, flip $ps,rq$ on $K$, doubling $pr$. In either case remove the double by a vertical-plane flip.
* Otherwise the north and east neighbours both have height $m$. The face southeast of $f$ has height $m-1$ by the choice of row and adjacency to $g$. Thus $ra$ is occupied on $K$ (it continues $pr$). If the face northeast of $f$ is lower, $qb$ is occupied too. These are opposite sides of $g$ with coherent arrows, so flip $ra,qb$ on $K$ to $rq,ab$. The preceding $K$ flip and removal of the double now work.
* The remaining case has four heights $m$ around $q$, so it is a jewel. Replace $pr$ on $H$, $ps$ on $K$ and the jewel at $q$ by $rq$ on $H$, $sq$ on $K$ and a jewel at $p$. This is a trit. The projected change subtracts the boundary of $f$ with the chosen sign, lowering only $f$ by one. There is no new double. The east neighbour $g$ still has height $m$ and is next in the same row. Its southwest corner $r$ has east edge $ra$ on $K$ and north edge $rq$ on $H$.

This argument includes the boundary. A face of positive height is inside the rectangle, so all four sites of any such face exist. If the base has width one there is no cycle and the double removal already suffices.

## 2. The two-jewel move

In **any** flip component other than that of $T_0$, take a tiling $x$ maximizing $V$ and, among those, minimizing
$$
Y(x)=\sum_{(i,j)\ \mathrm{a\ jewel}}j,
$$
where rows increase northward. There are no doubles and there is a cycle. The first alternative of the corner lemma contradicts maximality. Thus $q$ is a jewel. Do the trit, obtaining $x'$ with the same $V$.

Apply the corner lemma to $g$ in $x'$, with the same sign. If $b$ is a jewel there, it was already a jewel in $x$. In that case perform the following **four flips starting in $x$**.

1. Replace the jewels $q,b$ by the doubled edge $qb$.
2. Flip $ra,qb$ to $rq,ab$ on $K$.
3. Flip $ps,rq$ to $pr,sq$ on $K$.
4. Replace the doubled $pr$ by jewels $p,r$.

The starting edges $ra,ps$ on $K$ were proved present in §1. This is exactly the endpoint of the two successive corner trits. There are as many jewels as in $x$, and $Y$ drops by two, a contradiction. The intermediate dip in $V$ is allowed because the optimization is over the entire flip component.

Hence $b$ is horizontal in $x'$. The corner lemma at $g$ gives a gain of two by at most three flips. This proves the following stronger fact, with **no twist hypothesis**. From any such chosen $x$, one trit followed by at most three flips gives $V=M(C)+2$. The sign of this trit is unspecified.

## 3. The return trit and connectivity

Here is the signed argument from [FUNNEL.md §§1–3](FUNNEL.md), included to make the dependence on the rectangle explicit. Let $B,T$ be the directed steps **from** a site to its bottom and top partners, both zero at a jewel. Then
$$
4\operatorname{Tw}=\sum_p\det(B(p),T(p)).
$$
Only perpendicular pairs sharing a projected site contribute to the vertical shade formula. The two parity factors are opposite and the upper vector occurs first, giving this order. We use flip invariance and the integrality of twist from [Milet–Saldanha, Definition 3.4 and Theorem 1](https://arxiv.org/abs/1410.7693).

At a bend set $u=B(p), v=T(p)$, $r=p+u,s=p+v,q=p+u+v$ and $\epsilon=\det(u,v)$. **The rectangle ensures $q$ exists whenever $r,s$ do**, in every orientation. A jewel at $q$ gives a trit changing twist by $-\epsilon$. The determinant sum at $p,q$ changes by $-2\epsilon$ and each of $r,s$ contributes another $-\epsilon$ to the change, since $T(r)\in\{u,-v\}$ and $B(s)\in\{v,-u\}$.

For positive twist take a vertical maximizer. There is a positive bend. Suppose no positive bend has a jewel opposite it. At each such bend there are only the following possibilities.

* A backward edge $qs$ on the bottom or $qr$ on top lets one floor flip double $ps$ or $pr$. This contradicts maximality. The other backward partners are already occupied.
* Without doubles the directions at $q$ must now be $(u,v)$ or $(v,u)$. The first continues the same bend.
* In the second case $T(r)=u$ would allow a top flip at $r,q$ creating $rq$, and $B(s)=v$ would allow a bottom flip at $s,q$ creating $sq$. Each reduces to the forbidden backward case. Thus $r,s$ both have directions $(-u,-v)$.

Fix an initial positive pair $(u,v)$. Among all bends of this pair or its simultaneous negative, maximize the transverse coordinate $p\cdot(u-v)$ using that fixed vector. On this diagonal pick an ordered pair $(u',v')$ occurring there and maximize $p\cdot(u'+v')$ for that pair. Continuation contradicts the second maximum. Two reversed bends contradict the first, since one has transverse coordinate larger by one. This proves **F** at every vertical maximizer. Exchanging floors gives the other sign. The same reasoning works whenever no gain by at most three flips is possible.

Now start at twist zero outside the component of $T_0$. Section 2 gives $M(C')\ge M(C)+2$ at twist $+1$ or $-1$. At a maximizer in $C'$, F supplies a trit toward zero. It preserves $V$, proving the claimed inequality for $C''$. Iteration stops at the component of $T_0$ after at most $\lfloor(ab-M(C))/2\rfloor$ excursions, since $V\le ab$ and only $T_0$ attains $ab$. This proves Z+ and Z1. From arbitrary twist use F repeatedly until reaching zero, then use Z1. Reversing paths connects any two tilings.

Two-floor connectivity was known by [Milet, Proposition 3.12 and Lemma 3.13](https://arxiv.org/abs/1503.04617). The corner choice is related to his innermost-cycle argument. Here the four flips force a strict gain in a single excursion, and F controls the sign of the return. No area descent theorem or computational result is assumed.

## 4. The two components of size seven

On $3\times7$ put one perimeter cycle around each of $(1,1)$ and $(1,5)$, in opposite senses, and leave row $y=3$ vertical. In the lower block take $pr$ on the bottom at its southwest corner, in the upper block on top. Alternate floors around each perimeter. Interchanging floors gives the other tiling. The eight bends from the two cycles cancel in the determinant sum.

Each has five jewels. The only initial flips double either adjacent pair of the middle row. Each choice permits the inverse or a floor flip attaching the doubled edge to one of the two cycles. After attachment only the inverse is available, by inspection of the squares. This gives $1+2+4=7$ tilings per component, with a unique maximizer.

Use the diagram of §1 in the lower block. The trit moves the centre jewel to $p$, changing twist by $-1$ in the first tiling. Now $rq$ and $ab$ on $H$ flip to $ra,qb$. This doubles $ra$ because $K$ already has $ra$. Removing the double raises $V$ from five to seven. The corresponding trit in the upper block has opposite sign and returns to zero with seven jewels. Two more flips there give nine. The floor-swapped walk reverses both signs. The two extra verticals in each block come from the other two sites of its bottom row.

## 5. Checks

Run the Python scripts here with assertions enabled. On $3\times5$ and $3\times7$, `z1_two.py a b` and `socks.py rect a b --z` agreed on the twist range, the multiset of zero-component sizes and the number of window-one classes meeting zero. The former uses actual cube partners and the shade determinant. It does not test Z+.

The latter uses the projection and all move cases in [DUPLEX.md §3](DUPLEX.md). All doubled edges can be removed by flips, so a sock with mask $J$ contributes a maximum of exactly $|J|$ jewels. The sum of the matching weights gives component size in tilings. After unioning all flip edges we retain every trit adjacency between roots. Contracting flips before imposing the window is exact since flips preserve twist. Add edges by the larger absolute endpoint twist and test the first connected window on zero roots. At window one check for a strictly better zero root both in the same connected class and at distance two via trit edges. The latter is precisely Z+. The all-zero field represents $T_0$. Total weights agreed with `count.py` in every box.

All lengths in $3\times3$–$3\times11$, $4\times4$–$4\times8$, $5\times5$–$5\times6$ passed. Only split zero levels are tabulated. Each entry after the large component is **multiplicity × (size, best vertical count)**. The large component has maximum $ab$.

| Base | Size containing $T_0$ | Other zero components | Least window $k$ |
|---|---:|---|---:|
| 3×7 | 856,617 | 2 × (7, 5) | 1 |
| 3×8 | 6,678,814 | 4 × (35, 8) | 1 |
| 3×9 | 52,038,881 | 2 × (1,243, 11), 2 × (175, 11) | 1 |
| 3×10 | 405,574,845 | 4 × (6,978, 14) | 1 |
| 3×11 | 3,160,592,244 | 2 × (146,327, 17), 2 × (38,705, 17) | 1 |
| 4×6 | 8,757,605 | 4 × (25, 8) | 1 |
| 4×7 | 146,415,229 | 4 × (1,225, 12) | 1 |
| 4×8 | 2,450,757,177 | 4 × (43,450, 16), 4 × (1, 8) | 1 |
| 5×6 | 657,568,299 | 4 × (3,165, 14) | 1 |

There were **zero failures** of either improvement test among the 38 smaller zero components. Window zero cannot suffice in these rows because no trit stays at zero.

**Move replay.** `python check_z_rect2.py a b` uses only `landscape.py`. It lists real tilings, skips immediate doubles, integrates the horizontal edges, and tries both height signs when available. It checks the prescribed squares and hexagons, the changed height, the next corner with exchanged floors, jewel sets, twist changes and exact equality of the two-trit and four-flip endpoints. All lengths passed from 1×1 through 1×5, 2×2 through 2×7, 3×3 through 3×7 and 4×4 through 4×5. These are corner tests per sign, so one tiling can contribute twice.

| Base | 2 flips | 3 flips | Trit + 2 flips | Trit + 3 flips | Four-flip replacement |
|---|---:|---:|---:|---:|---:|
| 3×7 | 11,186 | 906 | 1,102 | 0 | 0 |
| 4×5 | 9,210 | 676 | 572 | 128 | 158 |

The separate checks of F, including the larger sock runs, are in [FUNNEL.md §5](FUNNEL.md).

## 6. What carries to four floors?

Number the floors $0,1,2,3$. Write $D(t)$ for the number of verticals between floors 1 and 2. Call a tiling split if $D=0$.

**Reduction.** Any flip component containing a split tiling satisfies F if its twist is nonzero and Z1 if its twist is zero. Indeed the two independent slab twists add by [Milet–Saldanha, Theorem 1(iv)](https://arxiv.org/abs/1410.7693). The constant in that theorem vanishes by evaluating on $T_0$. For positive total twist one slab is positive and supplies the desired trit after flips. Likewise for negative. At zero write the twists as $(k,-k)$. For $k\ne0$ apply F once in each slab toward its own zero, staying in the total window $[-1,1]$ and reducing $|k|$ by one. Repeat, then use Z1 in one slab at a time. As a check, all 52,441 ordered pairs of $3\times3\times2$ tilings gave the additive twist by the four-floor shade formula. The 51,531 pairs of total twist zero joined within the window by moves in single slabs.

For the other components the steps have different prospects.

* **Height and corner.** A middle-gap domino leaves a site with only one horizontal partner in each slab. Projecting either slab can produce open paths. The full projection can have multiple strands at a site. A highest face need not give two edges on the two floors of one pair. The single-cycle local picture in §1 is lost.
* **Moves.** The trit, doubled-edge flip and four-flip replacement remain valid on their exact supports in any adjacent pair of floors. A middle-gap vertical at $q$ cannot play the role of the required jewel on floors 0 and 1. The rectangle supplies the column but cannot supply a free cube on the required floor. Counting only aligned verticals also gives no credit for creating two middle-gap verticals.
* **Sign.** Trit signs still have the local rule, but the shade sum includes pairs on nonadjacent floors. The two-floor inference from a positive determinant sum to an available positive bend in one slab needs a new argument. Even a vertical maximum can require setup flips, as in [FUNNEL.md §6](FUNNEL.md).
* **Induction.** A strict improvement at zero after each excursion would still suffice. The split reduction suggests minimizing $D$ over the full flip component. A trit preserves $D$ because its vertical stays in the same gap. The improvement can occur after the return trit, including subsequent flips.

**A test of the timing of the gain.** Run `python check_z_four.py`. Of the 12 isolated zero tilings in the orbit in `z1.py`, four are already split. The two disjoint flip components of size 283,044 each contain 32,768 split tilings apiece. For each of the other eight singletons, $D=4$. Each of its 16 trit neighbours has a flip closure of size 236 with minimum $D=4$. Thus no first trit and subsequent flips can reduce $D$. Nevertheless a trit, two flips and a return trit with $D=4$ throughout reach one of the two components with minimum zero. The checker enumerates the closures and replays the moves. Completeness of the list of smaller components of $4^3$ uses [Milet, Table 4.1](https://arxiv.org/abs/1503.04617).

The rerun of `python va_test.py 2 3 6` found two nine-tiling classes outside the main class at aligned-vertical level 8. This rules out insisting on monotone aligned count along the entire path. The component argument allows dips, as the four-flip replacement illustrates, but does not by itself remove shifted verticals.

**For connectivity alone the twist is not needed.** Section 2 uses no twist, and in four floors every split tiling is a pair of two-floor tilings. Two-floor boxes are connected, so all split tilings form one class. Hence an $a\times b\times4$ box is connected if and only if every tiling reaches $D=0$. This is the cut reduction of [PC4168.md](PC4168.md) for one fixed plane, and it is equivalent to the four-floor theorem.

**Next test.** In four floors, for a zero component $C$ with $\min_C D>0$, can one excursion reach a zero component with strictly smaller minimum $D$? Measure the minimum after allowing the final flips. This suffices for Z1 by the split reduction. It leaves F for nonsplit components separate. The first open box to target is $6\times6\times4$.

## 7. Reread and limits

I rechecked the proof with the two floor names interchanged. The east edge $ra$ follows from the lower row bound only when $g$ is high, exactly when it is needed. The trit changes just $f$, so the same choice of sign selects $g$ next. The four-flip comparison starts before the trit, and it restores the count while lowering the row sum. Strictness in §3 uses the middle **maximum**. An arbitrary return trit need not keep that maximum.

A second check re-derived §§1–3 and found no gap. Its black-box test `python review_z2.py a b` uses only `landscape.py`. It checks the twist-free claim of §2 at every chosen maximizer and Z+ on every component. It passed on all two-floor boxes through 3×7, transposed orientations included. The hand proof has no outside review or formal verification. Enumeration tests are checks, with no SAT step or computational premise in the two-floor theorem. The four-floor census was not independently reproduced. The proposed reduction of the minimum number of middle-gap verticals and general box connectivity remain open.
