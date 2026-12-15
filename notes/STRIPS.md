# Cutting an interior band of a box

Let the box have width $w\ge 2$, length $l$ and height $2h$. The coordinates $x,y,z$ increase east, north and up. Pair the floors in the height direction, starting at the bottom. Call a band of $n$ consecutive rows in the length direction **clean** if no domino in those rows crosses between different floor pairs. The band spans all $w$ columns and all $2h$ floors. Dominoes can enter or leave at either end of the band.

**Theorem 1.** If a tiling contains a clean band with
$$
n\ge 4w+2h+2,
$$
then flips and trits supported in the band give a cut perpendicular to the length direction. No conditions on the dominoes entering either end are needed. In particular the original band may be strictly inside the box.

The [side-face criterion](../notes/BOUNDARY.md#5-cutting-a-whole-side-face) works with a shorter band when one end is a box face. The difficulty inside the box is that an individual pair can carry a nonzero signed flow through every row of the band. We straighten these flows, distribute them over the width and cancel them across floor pairs. The intermediate moves may introduce dominoes between different pairs. [Theorem 12](#6-a-bound-in-terms-of-the-signed-flow) replaces the height term by a quantity measured on a single interface and gives a complementary lower bound.

## 1. Heights with two open ends

Consider a single pair of floors on a $w\times n$ rectangle, with $n\ge 2$. Use site indices $1,\ldots,w$ and $1,\ldots,n$. Allow missing cells on the north and south rows, at most one at each site. In a clean band, two cells at the same site may initially be paired to the exterior. For the moment assume that case has been removed. We address the end convention in Section 4.

Orient all dominoes in the box from black to white in the three-dimensional checkerboard coloring. This gives opposite planar conventions on the two floors. Project the horizontal dominoes to signed arrows, and flip aligned copies to vertical dominoes within the pair. We call this cleanup. The site's two cells then either form a vertical pair, support two arrows of opposite incidences, or support one arrow when one cell is missing.

Use [the face heights and separate exterior values](../notes/BOUNDARY.md#1-boundary-values-of-the-signed-height). Index faces by their southwest sites, so internal faces have indices $1\le x<w$, $1\le y<n$. Exterior squares along the four sides have $x=0,w$ or $y=0,n$, excluding the diagonal corners. Given a tiling, its signed flow along each edge is the height on the left minus the height on the right. The exterior values $g$ are prescribed by the missing cells up to a common constant. Set the west values to zero. The east values are a constant $c$, since there are no missing cells along these sides except possibly at the corners. In this convention the total signed northward flow across every row interface in the pair is $-c$, by telescoping from west to east.

The following facts will be used throughout.

* Two squares touching at a grid site differ in height by at most one, even when one or both are exterior. This follows from the one incoming and one outgoing arrow at an occupied interior site, or the single arrow and the compensating exterior step at a missing cell.
* At height $k>0$, any side of a face facing a lower neighbor has an actual counterclockwise arrow. The same statement with clockwise arrows holds at a negative face facing a higher neighbor.
* On the north and south sides $|g(p)|\le p$ at column $p$. The first step around the west corner costs at most one and each subsequent step at most one. Also $|g(p)-c|\le w-p$ by reading from the east.

We minimize $\sum_f |H(f)|$ over the component under flips and trits within the pair, summing over internal faces. Cleanup does not change this quantity. Define the two bounds at an internal face $f$ by
$$
P(f)=\max\big(0,\max_b(g(b)-\|f-b\|_\infty)\big),\qquad
Q(f)=\max\big(0,\max_b(-g(b)-\|f-b\|_\infty)\big),
$$
where $b$ ranges over the exterior squares. A shortest chain of side or corner contacts gives $H(f)\ge P(f)$ whenever $P(f)>0$, and $H(f)\le -Q(f)$ whenever $Q(f)>0$. This uses no monotonicity of the boundary data.

## 2. Following an obstruction to the west

Call an internal face excessive if $H(f)>P(f)$. If such faces exist let $k$ be the largest height of an excessive face. Let $S$ consist of **all** excessive faces of that height. Necessarily $k\ge 1$. A square touching a face of $S$ cannot have height larger than $k$. Indeed a larger internal height would be forced by $P$, whose values at touching faces differ by at most one. A larger exterior height gives the same contradiction directly.

**Lemma 2.** Every face $f$ in $S$ has a corner at which both side neighbors have height $k$ and the diagonal neighbor exists and has smaller height.

**Proof.** Suppose there is no such corner. At any corner where both side neighbors have height $k$, all incident heights are then equal. This is also true at a corner of the whole rectangle, where only three squares occur. All incident grid edges have zero flow, so the vertex is a vertical pair after cleanup.

If two opposite sides face lower heights, flip those two dominoes. If exactly two adjacent sides face lower heights, use a trit with the vertical pair at the opposite corner. If just one side faces a lower height, turn the vertical pairs on the opposite side into horizontal copies and flip the copy on the floor of the first domino with that domino. If no side faces a lower height, all four corners carry vertical pairs. Turn them into copies of two opposite sides, then flip in one floor, choosing the sense that decreases the height. These operations cover every case since three or four lower sides include opposite ones. Each operation subtracts the counterclockwise unit circulation of the face, decreasing the sum of absolute heights. This contradicts the minimum. $\square$

A face of height $k$ outside $S$ is either exterior or has $P=k$. We say that such a face is forced at level $k$. Write $d(y)=\min(y,n-y)$ for distance to the nearer end.

**Lemma 3.** For every $(x,y)\in S$,
$$
d(y)\le x-k+1.
$$
If the corner in Lemma 2 can be chosen on the west side of the face then $d(y)\le x-k$.

**Proof.** First suppose a corner points west. In coordinates let $a=(x,y)$, let $b=(x-1,y)$ be its west neighbor, and write $t=(0,\pm1)$ for the other direction of that corner. Thus
$$
H(b)=H(a+t)=k,\qquad H(b+t)<k.
$$
We describe a step west, stopping when it finds a forced square. In each step the column decreases by one and the row changes by at most one.

If $b$ is forced, stop there. Otherwise $b\in S$. Its corner from Lemma 2 must point in direction $-t$ vertically, since $b+t$ has height less than $k$. If it points west horizontally, continue from $b$. If it points east, its other neighbor $b-t$ has height $k$ and the diagonal $a-t$ has smaller height. Go to $b-t$. If it is forced, stop. Otherwise its east neighbor $a-t$ is lower, so its corner must point west. This proves the step rule.

If the initial corner points east instead, start by moving vertically to the other neighbor of height $k$ at that corner. Its east neighbor is lower. It is either forced or has a west-pointing corner. This costs one extra vertical step and no horizontal displacement.

The west exterior has height zero, so the process must terminate at a forced square $(p,q)$ of height $k$ with $p\ge1$. The neighbor immediately east of the terminal square is either lower than $k$ or is an excessive face of height $k$. This follows in each stopping case above.

We claim $d(q)\le p-k$. If the terminal square lies on the north or south exterior this follows from $g(p)\le p$. Otherwise a boundary square of height at least $k$ forces it. The west side cannot do this. The east side cannot either, because its contribution would force at least $k$ one step to the east as well, contradicting the stopping condition. The same reasoning excludes any forcing north or south square strictly east of column $p$. In fact, moving one column east would not increase the distance to that square. If the eastern neighbor is itself exterior, the same bound follows by a shortest contact path to it, including the corner step when needed.

Thus a forcing north or south square has column $j\le p$. Its value is at most $j$, so $d(q)\le g(j)-k\le p-k$. Summing the possible vertical displacements of the $x-p$ westward steps and the optional initial step proves the assertions. $\square$

**Lemma 4.** If $S$ is nonempty, its row indices include every integer strictly between $w-1-k$ and $n-(w-1-k)$. When $c=0$ one can replace $w-1-k$ by $\lfloor w/2\rfloor-k$ in both bounds.

**Proof.** From any face in $S$, use the step rule in Lemma 3 with north as the forward direction. The rule only uses the relative positions of the three equal heights and the lower diagonal, so it works after rotating the drawing. An optional initial sideways step is followed by northward steps each changing the column by at most one. It stops at a forced square whose southern neighbor is either lower or excessive at height $k$. It cannot stop on the east or west side, since that side has the same height one step south. The forward steps must stop at the latest when reaching the north exterior.

For an internal stop, the constant east and west sides cannot force it, since their contributions do not change one step south. The south side cannot force it either, since the distance to any south source does not increase on moving south. Hence the stop is on the north exterior or forced by it. In particular its row index is at least $n-(w-1-k)$ by the upper bound on the north values. This also covers a stop after just the initial sideways step. A stop at an exterior corner of the array of internal faces presents no exception, since the stopping condition explicitly requires the neighboring square behind it.

By reflection the southward walk ends in a row at most $w-1-k$. Every visited square except the two terminal squares belongs to $S$. The two walks start at the same face and skip no rows between the stops. This proves the first assertion. When $c=0$ both end boundaries satisfy $g(j)\le\min(j,w-j)$, giving the improvement. $\square$

**Theorem 5 (opposite sides).** For arbitrary missing cells on the two ends, at most one per site, every tiling reaches the same cleaned tiling of height $P-Q$ if $n\ge 2w$. When $c=0$, the conclusion holds already for $n\ge w$.

**Proof.** If $n\ge2w$ and there is a positive excess, Lemma 4 gives a face of $S$ at row $y=\lfloor n/2\rfloor$. But $d(y)\ge w$, while Lemma 3 gives $d(y)\le x-k+1\le w-1$.

Suppose $c=0$ and $n\ge w$. The same middle row belongs to $S$ in the sense that it contains at least one face of $S$, by the improved bound in Lemma 4. Take such a face and if necessary reflect horizontally so that its chosen corner points west. Both side values are zero. Lemma 3 and its reflection give
$$
d(y)\le x-k,\qquad d(y)\le w-x-k+1.
$$
Their sum implies $2\lfloor n/2\rfloor\le w-2k+1$. The only remaining possibility is $n=w=2m+1$, $y=m$, $k=1$, $x=m+1$.

In that case the westward walk must decrease its row by one in the first step. Indeed it has no initial extra step, its total bound $x-k=m$ is attained and the nearer end is uniquely the south. A first step with unchanged or increased row would leave the distance to the nearer end at least $m$, with at most $m-1$ remaining in the bound. A diagonal southwest step in the rule is possible only if the initial corner points northwest. Now start the reflected eastward walk with this same corner. Its extra step is **north**, to row $m+1$ which is still distance $m$ from the nearer end. The remaining bound without the extra step is $w-x-k=m-1$, again impossible.

This excludes positive excess. Reversing all signs excludes negative excess by the same proof. Thus each component minimum has height $P-Q$. After cleanup the height determines all arrows and hence all dominoes, proving connectivity. $\square$

### Straight lines in the middle

For $n\ge2w$, in rows of faces $w\le y\le n-w$ neither end can force a nonzero height. The west value is zero. The common height of Theorem 5 in this range is consequently
$$
H(x,y)=\operatorname{sgn}(c)\max(0,|c|-(w-x)).
$$
We use $\operatorname{sgn}(0)=0$. The same formula holds on the two lateral boundaries.

A **lane** in a column means that every neighboring pair of rows along that column is joined by one lengthwise domino, alternating between the two floors. All such dominoes have the same signed direction in the projection. Taking the differences of the displayed heights shows the following.

* In the $n-2w$ site rows $w+1,\ldots,n-w$, the easternmost $|c|$ columns carry lanes, all of sign $-\operatorname{sgn}(c)$.
* All other sites of those rows are paired between the two floors. There are no dominoes in the width direction there.

At a trimmed end of a lane the next lengthwise domino can run into the discarded row. We will use only moves whose cells lie within the current rows. For the balanced case $c=0$, even when $w\le n<2w$, the middle face row $y=\lfloor n/2\rfloor$ has height zero throughout by the improved boundary bound. It gives a cut between site rows $y$ and $y+1$.

## 3. Moving and canceling lanes

From now on all row intervals used for these operations have even length. Discarding a row means leaving it fixed in later operations.

**Lemma 6.** Within one pair, a lane can move one column sideways into an adjacent column of vertical pairs, at a cost of discarding one row at each end. Its sign is preserved. Disjoint such steps can be taken simultaneously.

**Proof.** Number the current rows $1,\ldots,L$ locally. Call the lane column $a$ and the other column $b$. On row pairs $(1,2),(3,4),\ldots,(L-1,L)$ the lane uses the same floor, say $U$. In column $b$ flip the two vertical dominoes in each row pair into two lengthwise copies. In floor $U$ flip the two parallel lengthwise dominoes in $a,b$ to two widthwise dominoes.

On row pairs $(2,3),(4,5),\ldots,(L-2,L-1)$, flip the widthwise dominoes in $U$ into two lengthwise ones. The copy in $a$ agrees with the original lane on the other floor, so cancel them to vertical dominoes. This leaves vertical pairs in $a$ throughout the retained rows, and the alternating lengthwise pattern in $b$. Changing both column and floor preserves the sign. $\square$

**Corollary 7.** Starting with $s$ lanes in the easternmost $s$ columns of a floor pair, we can put them on any specified $s$ distinct columns using at most $w-1$ rounds of Lemma 6.

**Proof.** Index lanes from west to east by $i=1,\ldots,s$. Their initial positions are $a_i=w-s+i$ and their targets satisfy $i\le b_i\le a_i$ and $b_i<b_{i+1}$. Start lane $i$ in round $i$ and move it west each round until it reaches $b_i$. Whenever it moves from position $p$, its predecessor is at most $p-2$. Indeed that predecessor started one round earlier and one column farther west, or has already reached $b_{i-1}<b_i\le p-1$. The moves thus have disjoint supports. The last possible move of lane $i$ occurs in round $i+a_i-b_i-1\le w-1$. $\square$

**Lemma 8.** In a fixed column suppose two active floor pairs carry lanes of opposite sign, with only vertical pairs between them. Both lanes can be removed, leaving all sites from the lower pair through the upper pair vertically tiled in their original floor pairs, at a cost of discarding two rows at each end.

**Proof.** Denote the floors of the lower pair by $a,a+1$ and those of the upper by $b,b+1$. Thus $a,b$ are even. Across one parity of row interfaces the two lanes are on $a+1$ and $b$, the floors facing each other. Across the opposite parity they are on $a$ and $b+1$. This follows because at the same column and row interface the two opposite signs use opposite floor parities.

For each row pair of the first parity wholly in the current interval, flip the intervening vertical pairs into lengthwise copies. There is now one lengthwise domino on every floor from $a+1$ to $b$. Pair these in order from $a+1$ and flip to verticals. The entire inner interval of floors is now paired vertically with the shifted pairing on these rows.

Next take each row pair of the other parity for which **both** rows were covered by the first step. Flip the new inner vertical pairs to lengthwise copies. Together with the outer two lane dominoes these fill every floor from $a$ through $b+1$. Flip from $a$ in consecutive pairs, restoring the original vertical pairing throughout. Every row at distance at least two from the ends participates in this second step, whichever parity came first. $\square$

## 4. Proof of Theorem 1

Reserve the first and last rows of the clean band. At either interface with the reserved rows, flip every pair of aligned lengthwise dominoes lying in the same floor pair into two vertical dominoes. These flips use only cells of the given band. On the remaining $n-2$ rows the exceptions in each floor pair are now missing cells along the two ends, at most one per site. Leave the remaining dominoes entering these ends fixed.

Apply Theorem 5 independently in each pair. Trim $w$ more rows from each end to obtain the straight patterns of Section 2. If necessary discard one further row to keep even length. The retained length is at least $2w+2h$, since this lower bound is even.

The sum of the signed flows of all pairs is zero. Across any full row interface in the original box the signed number of dominoes pointing north equals the difference between black and white counts on its south side, which vanishes by even height. The same identity holds after the moves. Thus the total number of positive lanes equals the total number of negative lanes.

Assign the positive lanes to columns $1,\ldots,w,1,\ldots$ cyclically, taking all lanes of each positive pair consecutively. Do the same for the negative lanes, starting again at column one. Each pair has at most $w$ lanes, so no pair is assigned the same column twice. Each column receives equally many positive and negative lanes. Implement all the assignments by Corollary 7 in parallel, using the same trimming at every pair. At least $2h+2$ rows remain.

In each column independently, read the signs of the remaining lanes in increasing floor order, omitting the inactive pairs. A nonempty balanced list contains two consecutive opposite signs. Use Lemma 8 on those two, doing this in every nonempty column in parallel. The lists stay balanced and lose two entries in each nonempty column. After at most $\lfloor h/2\rfloor$ rounds every list is empty. The final number of retained rows is at least
$$
2h+2-4\lfloor h/2\rfloor\ge 2.
$$
Every cell of these rows is paired vertically within its floor pair. There is a cut between the rows. This proves Theorem 1. $\square$

**Corollary 9.** If a clean band has zero signed flow in **each** pair, $n\ge w+2$ suffices. If there are no double omissions on its ends, $n\ge w$ suffices.

**Proof.** After reserving the two rows if necessary, the balanced assertion of Theorem 5 gives the same middle cut in all pairs. The preliminary flips do not change the signed flows. $\square$

## 5. Moving obstructions out of an interior interval

One can test the clean band condition over an entire component of flips in planes containing the length direction. Read the rows in increasing order from south to north as levels of the [vertical-flip normal form](../notes/AXIS.md#1-a-normal-form-at-fixed-box-height), with base $w\times 2h$. Use one-based row indices. A forbidden event here means a horizontal edge of that trace across two different floor pairs, that is, from height $2i-1$ to $2i$ in zero-based floor coordinates.

For an occurrence $e$ of the reduced trace let $d(e)$ and $u(e)$ be the longest predecessor and successor chain lengths, respectively, including $e$. Its earliest and latest rows are
$$
a(e)=d(e),\qquad b(e)=l+1-u(e).
$$

**Proposition 10.** For any row interval $[s,t]$ a clean band on precisely those rows can be attained by the indicated flips if and only if there is no forbidden occurrence $e$ with
$$
s\le a(e)\le b(e)\le t.
$$
Here no restriction is imposed on rows outside the interval. The same test works with any chosen set of forbidden edge labels.

**Proof.** In any representative, mark the occurrences surviving reduction. A predecessor chain in the survivors must occupy strictly increasing rows, as must a successor chain. Thus every surviving occurrence lies in its indicated interval, proving necessity even in representatives with extra canceling pairs.

For sufficiency take the upward closure of all forbidden occurrences with $a(e)\ge s$ in the order of the reduced trace. Every generator of this upward closure has $b(e)>t$ by hypothesis, and so does every successor. Put all events in this closure in their latest rows and keep all remaining events in their earliest rows. Every remaining forbidden occurrence has $a(e)<s$.

This mixed placement is accessible. Starting at the earliest placement, move the events of the upward closure to their latest rows in reverse order, using two-row slides. All successors have already moved since the set is upward closed. No predecessor interferes with moving an event later and its row parity is unchanged. This proves sufficiency. $\square$

**Corollary 11.** In a smallest disconnected box choose a component missing the straight tilings and any coordinates with height $2h$. Put $n=4w+2h+2$. In the reduced trace of **every** tiling in this component, each interval of $n$ rows contains the entire possible row range of a forbidden occurrence. That occurrence lies on an overlapping chain of length at least $l-n+1$. There are at least $\lfloor l/n\rfloor$ distinct such occurrences.

**Proof.** Otherwise Proposition 10 and Theorem 1 give a cut, contradicting [volume induction](../notes/PC4168.md#1-a-reduction-allowing-all-three-axes). Concatenating the two chains through an occurrence gives length $d(e)+u(e)-1=l-(b(e)-a(e))\ge l-n+1$. Use disjoint intervals to count distinct occurrences. $\square$

This conclusion controls interior intervals as well as ends. It does not exclude configurations with unavoidable crossings throughout the box.

## 6. A bound in terms of the signed flow

The height term $2h$ in Theorem 1 can be reduced using data from a **single** cross-section of the band. For each floor pair $i=1,\ldots,h$ let $s_i$ be the signed northward flow at any interface between consecutive rows of the clean band, using the three-dimensional coloring. Its value is independent of the interface, since each row of a pair has equally many black and white cells and no domino leaves that pair through the height direction. Also $\sum_i s_i=0$. Put
$$
D_j=\sum_{i=1}^j s_i,\qquad
\Delta=\max_{0\le j\le h}|D_j|.
$$

**Theorem 12.** A cut is reachable by moves supported in a clean band if
$$
n\ \ge\ 4w+4\left\lceil\frac{\Delta}{w}\right\rceil+2.
$$
Conversely, if such moves give a cut after the first $k$ rows of the band, with $0<k<n$, then
$$
\Delta\ \le\ \min\left(\left\lceil\frac{wk}{2}\right\rceil,
                              \left\lceil\frac{w(n-k)}{2}\right\rceil\right).
$$
Both bounds concern a cut across the length direction. The necessary bound applies even if the intermediate tilings cease to respect the floor pairing.

**Proof of sufficiency.** Use Theorem 1 through the lane assignment, taking the positive pairs in increasing order of height and the negative pairs also in increasing order of height. The number of lanes of pair $i$ is $|s_i|$, with its indicated sign. Indeed the preliminary end flips remove opposite signed copies, and moves within one pair leave its net flow unchanged by conservation at the fixed ends.

In the first $j$ pairs let $p_j$ and $q_j$ count the positive and negative lanes. The columns for these two lists are the first $p_j$ and the first $q_j$ terms of the **same** periodic sequence $1,\ldots,w,1,\ldots,w,\ldots$. After canceling their common initial segment in this count, just $|p_j-q_j|=|D_j|$ consecutive terms remain. Thus in every column, every prefix of its sign list has sum of absolute value at most
$$
d=\lceil\Delta/w\rceil.
$$

To cancel such a list, read it in order, pushing each new sign onto a stack unless the top has opposite sign. In that case pop the top and pair it with the new sign. At every step the stack has just one sign type, so its size is the absolute prefix sum. It ends empty. The pairs do not cross and their nesting depth is at most $d$. In each round cancel **all** currently innermost pairs. Their intervals of floors are disjoint in each column, and pairs already canceled have left vertical dominoes in the original pairing by Lemma 8. Thus at most $d$ rounds suffice, each discarding two rows at each end.

The preliminary reservations, straightening and shifts use $2+2w+2(w-1)=4w$ rows, plus at most one to obtain even length. The assumed lower bound is even, so rounding down the original length to even preserves it. At least two vertical rows remain after cancellation. $\square$

**Proof of necessity.** Fix $j$ and consider the first $k$ rows of the band in the lowest $2j$ floors. This subbox is color-balanced. Originally it sends a net $D_j$ north through the proposed cut, with zero flow through its upper surface. Its south boundary is fixed throughout. Once the cut is achieved the same net $D_j$ must exit through the upper surface. Each positive contribution needs a different black site on that surface, and each negative contribution needs a different white site. The surface is a $w\times k$ checkerboard, proving the first bound. The other $n-k$ rows give the second. The extreme indices $0,h$ have zero flow. $\square$

### The dependence on height is necessary for moves inside a band

For any $w\ge2$ and $m\ge1$, take $h=2m$. Put positive lanes in all columns of the first $m$ pairs and negative lanes in all columns of the remaining $m$ pairs. There are no crossings between floor pairs. Here $\Delta=mw$. Theorem 12 requires at least $2m$ rows on **each** side of the cut, since $\lceil w(2m-1)/2\rceil<mw$. A band of $4m-1=2h-1$ such rows cannot be cut internally by moves confined to it.

These data occur in a genuine finite box. Begin with the indicated pattern on a strip infinite in the length direction, matching each lane alternately on its two floors with the specified sign. Only finite portions will be used. On each side of the desired band, take a separate interval of $4m+2$ rows. In each of these intervals independently use Lemma 8 in each column $m$ times, starting with the two middle pairs and proceeding outwards. The two central rows of each interval are then tiled within the original floor pairs. Restrict the resulting matching to the finite box between the two cuts so obtained. The desired band has remained unchanged.

For fixed width this gives the same leading coefficient of height as Theorem 1. The example limits what is possible with the exterior fixed. It is not a counterexample to connectivity of full boxes.

### A constraint on crossings outside the band

Suppose there are $m_j^-$ and $m_j^+$ dominoes crossing between floor pairs $j$ and $j+1$ strictly south and strictly north of the clean band, respectively. Then
$$
|D_j|\le \min(m_j^-,m_j^+).
$$
Indeed apply color balance to the lowest $2j$ floors from the south box face up to an interface in the band. The only other flow out is across the height interface above those floors. Repeat from the north. In particular an obstruction to the sufficient bound of Theorem 12 requires a single height interface with many crossings on **both** sides of the band.

If $t$ is the total number of dominoes crossing between different floor pairs in the box, there is also the bound
$$
t\ \ge\ 2\sum_{j=1}^{h-1}|D_j|\ \ge\ \frac{2\Delta^2}{w}.
$$
For the last inequality interpolate $|D_j|$ linearly on $[0,h]$. The resulting graph starts and ends at zero and has slopes of magnitude at most $w$, since $|s_i|\le w$. It lies above the triangle of height $\Delta$ with slopes $w,-w$ based at a maximum. The integral is the displayed sum. Consequently the sufficient bound of Theorem 12 still holds with $\lceil\Delta/w\rceil$ replaced by $\lceil\sqrt{t/(2w)}\rceil$, independently of height.
