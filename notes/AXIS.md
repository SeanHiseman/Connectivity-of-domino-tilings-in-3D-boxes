# Exact end-floor reachability by flips in one direction

## Abstract

Fix a coordinate direction and allow every square flip whose plane contains it. We give a normal form for the resulting components of box tilings. It yields an exact planar matching test for removing an end floor, with no bound on the size of the box. In particular, it detects which horizontal dominoes are forced throughout the component. A second matching test handles flips confined to one interface. Applied to the [12 by 14 by 3 example](../notes/WINDOWS.md#5-a-full-box-requiring-an-initial-increase), the latter gives a cut in 62 flips and determines the smallest possible peak vertical count among all paths to any cut. We finish with a reduction for the unrestricted problem. The remaining question concerns changing the normal form by trits and transverse flips.

## 1. A normal form at fixed box height

Let $D$ be a rectangular grid of sites and $B=D\times\{0,\ldots,N-1\}$, $N\ge2$. Call the last direction vertical. A **vertical flip** exchanges two adjacent vertical dominoes with two horizontal copies of the same edge on consecutive floors. We allow either sense of the move at every height. This section makes no use of trits or flips inside a horizontal floor.

Record each horizontal domino as a letter, namely its edge in $D$. Read the floors in increasing order, writing each floor in any order. Letters with disjoint endpoints commute. Call an equivalence class under these commutations a trace. Equivalently retain the order in each column of the events incident to that column. These orders specify a partial order by transitivity. Any two linear extensions differ by interchanging consecutive incomparable events, as seen by moving the first event of one extension to the front of the other and repeating.

**Reduction.** Delete two copies of the same edge whenever they are consecutive in both endpoint columns. Every intervening letter in the reading order is disjoint from that edge, so the copies can be commuted together.

**Lemma 1.** The reduced trace is unique and invariant under vertical flips.

**Proof.** Every deletion shortens the trace. If two possible deletions use distinct occurrences, doing either leaves the other possible and the two orders give the same result. If they share an occurrence, the three letters are copies of the same edge consecutive in both columns. Either choice leaves one copy in the same position relative to every dependent event. Induction on the length now gives uniqueness. A vertical flip inserts or deletes such a pair. $\square$

Crucially the formal operations needed for reduction can be realized at the given height. In any column the first horizontal occurrence has even floor index. Successive horizontal occurrences differ by an odd number of floors, and the gap above the last occurrence has even size. These facts follow by counting the vertical pairs in each gap.

**Two-floor slide.** An edge at floor $k$ with both columns free of horizontal occurrences on floors $k-2,k-1$ can move down by two floors. The two sites directly underneath it must belong to vertical dominoes, which therefore run down to $k-2$. Flip those verticals to two copies of the edge, then flip the upper two copies back to verticals. The reverse slide works upwards.

Consequently a deletable pair has odd height difference. Slide the upper copy down until it is one floor above the lower copy and flip the pair away. This realizes the reduction. In particular these deletions do not assume that one may add an extra floor.

For a surviving event $e$ let $d(e)$ and $u(e)$ be the longest chain lengths ending and starting there, including $e$ itself. A chain may be computed by following consecutive events in columns, increasing in height. Set $H=\max_e d(e)$, or $0$ for the empty trace.

**Theorem 2.** Two tilings of the same box are connected by vertical flips if and only if their reduced traces agree. The earliest simultaneous placement of all events in the reduced trace puts $e$ at floor $d(e)-1$. The latest puts it at $N-u(e)$.

**Proof.** After all deletions, work in a linear extension of the surviving events. For the current event let $p$ be the larger floor of its two last predecessors in the columns, taking a missing predecessor to be at $-1$. Earlier events have already been moved as low as possible. Both previous heights differ from the present height by an odd integer, including the initial gap convention. Slide down to $p+1$. All the intermediate sites needed by the slides are free of horizontal dominoes. By the recurrence for longest chains, $p+1=d(e)-1$. This agrees with the lower bound imposed by any chain. Reflection proves the latest placement.

Either placement determines all remaining vertical pairs uniquely. The earliest placement is thus a common tiling of any two starting tilings with the same reduced trace. The converse is Lemma 1. $\square$

This is a constructive reduction. Each deletion costs at most $N$ flips including its slides, and each surviving event needs at most $N$ flips to move down. From an input with $m$ horizontal dominoes a bound of $Nm$ flips suffices to reach the earliest placement. For a direct implementation maintain a stack of live events per column. When an edge arrives, pop both stacks if the top entries identify the same event, and otherwise push one new event on both. The already processed trace is reduced, and an arriving letter can cancel only with a joint top. Two more scans compute the depths.

## 2. Forced dominoes and an exact face theorem

An event is critical if $d(e)+u(e)-1=N$. Equivalently it lies on a chain of length $N$. Its earliest and latest floor coincide.

**Theorem 3.** The horizontal dominoes common to every tiling in the vertical-flip component are exactly the critical events in their prescribed positions.

**Proof.** In any representative, choose a complete deletion order and mark the occurrences that survive. Their order in each column is unchanged. A chain of length $N$ among survivors occupies strictly increasing levels in the original representative and hence uses each level once. This forces every critical domino even in representatives with extra cancelling pairs.

Conversely, a universally present domino must occur in the earliest placement. If the event occupying it there is noncritical, start moving the events to their latest positions in reverse order of the partial order. This is the reflected sliding construction. Stop just after this event has moved up. Its old position is now vacant of that horizontal domino. All predecessors remain at their earliest positions and all successors in its columns are above it. This rules out universal presence. $\square$

One must distinguish repeated copies of a projected edge by their order. Intersecting just the earliest and latest geometric tilings need not compute the forced set.

**Theorem 4 (outer-floor matching criterion).** Choose either end floor. Let $F$ be the critical horizontal dominoes there, and $U=D\setminus V(F)$ the sites they leave free. Within the vertical-flip component the possible horizontal matchings on this floor are exactly

$$
F\cup P,\qquad P\text{ any matching of }D[U].
$$

In particular, if $\nu$ denotes maximum matching size, the smallest number of crossings at the end interface is
$$
\delta=|U|-2\nu(D[U]).
$$
The end floor can be cut off precisely when $\delta=0$.

**Proof.** Theorem 3 gives necessity. To treat the top floor, reduce and place everything at its earliest level. Any horizontal event still at level $N-1$ has $d=N$ and is critical. Hence all other top sites are paired straight down. For each edge of $P$ flip the two corresponding vertical dominoes. These moves have disjoint supports. Reflection gives the bottom case. $\square$

The result even specifies all possible sets of crossings at that end. A specified set $S$ is attainable exactly when $S\subseteq U$ and $U\setminus S$ is tileable. For $N\ge3$, if $H<N$ then $H\le N-2$. Indeed the highest occupied level of a nonempty earliest placement has even gap to the top boundary. Its two empty top floors give a cut, including when $D$ has odd area.

## 3. A more local test with a sharp bound on temporary increases

Fix any interface of a tiling. Let $R$ be the crossing sites and $M$ the planar matching of edges occurring horizontally on **both** incident floors. Write $V=R\cup V(M)$ and $G=D[V]$. Now allow only flips across this particular interface.

**Theorem 5.** The minimum reachable crossing count at the interface is $|V|-2\nu(G)$. It can be attained using at most two extra vertical dominoes above the initial total at any time. The same bound applies if each successive increase is required to be undone before the next increase.

**Proof.** Such flips leave $V$ and all dominoes off its two copies unchanged. Each configuration is a planar matching on $V$ with a vertical domino at each unmatched site. A flip inserts or deletes one matching edge. Any matching can be reached by deleting the old edges and inserting the new ones, which proves the minimum.

For the sharper bound, compare $M$ with a maximum matching. Their symmetric difference decomposes into alternating paths and cycles. If $M$ is smaller, some path has one more maximum-matching edge. Both ends are unmatched in $M$. Write it as $v_0,\ldots,v_{2k+1}$ with old pairs $v_1v_2,v_3v_4,\ldots$. Delete $v_1v_2$ and immediately insert $v_0v_1$. The unmatched site advances to $v_2$. Repeat, then insert the last edge between the two unmatched sites. Each deletion temporarily adds two vertical dominoes. Each full augmentation reduces the total by two. Repeat until maximum size is reached. $\square$

In particular independent crossings alone give only a maximal matching. At a minimum-vertical tiling of an entire move component, the common-edge matching must be **maximum at every interface**, and it must remain so after any sequence preserving the minimized count. This includes all trits, flips inside floors, and any completed sequence of equal-size matching exchanges across one interface.

### The 12 by 14 by 3 box

Start with [barrier.txt](../code/cuts/barrier.txt) and choose the upper interface. There are 40 crossings there and 54 paired edges, giving $|V|=148$. [interface_check.py](../code/cuts/interface_check.py) supplies 20 vertex-disjoint augmenting paths. Nineteen have length three, and one has length five. Their 62 flips reach an upper cut while the number of vertical dominoes starts at 48, peaks at 50 and ends at 8.

Two optimality statements have different scopes.

* **Peak count, all elementary moves.** Every first flip or trit increases the count by two, by [the earlier certificate](../notes/WINDOWS.md#5-a-full-box-requiring-an-initial-increase). There is no initial cut. Thus 50 is the smallest possible peak on any path to any cut.
* **Length, only flips across the upper interface.** A final perfect matching has 74 edges. If $k$ old edges are missing from it, at least $k$ deletions and $20+k$ insertions are required. In the symmetric difference the 40 originally unmatched vertices are the ends of 20 augmenting paths. No path has length one since those sites are independent. If $k\le20$, all paths must have length three. Yet both sites 102 and 126 require 116 as the other endpoint of any length-three augmentation, impossible for disjoint paths. Thus $k\ge21$ and the lower bound is 62. The site index is $x+12y$.

For comparison, Theorem 4 permits vertical flips at every level of the chosen direction. The face tests for the same tiling give the following results. The two ends in a row are tested separately.

| Axis | Length | Free sites at low, high ends | Minimum crossings at low, high ends |
|---|---:|---|---|
| $x$ | 12 | 26, 26 | 0, 0 |
| $y$ | 14 | 14, 12 | 2, 2 |
| $z$ | 3 | 148, 148 | 0, 0 |

The low and high $y$ faces have isolated free sites $(11,0)$ and $(0,0)$ in $(x,z)$ coordinates respectively. Even parity forces at least two unmatched sites in each case. Pairing all available $z=1,2$ pairs attains the bound. The same pairing covers the low $x$ free sites and leaves only the adjacent pair $(9,2),(10,2)$ on the high $x$ face in $(y,z)$ coordinates. For the high $z$ face use the 148-site matching above. For the low $z$ face use the pairs $(i,i+12)$ starting at $35,46,50,52,57,59,63,70,74,83,100,107,115,126,134,137$, then pair the remaining runs along each row. All three reduced traces have full height. Thus the end-floor matching criterion can succeed even when no two floors can be emptied of horizontal dominoes in that direction.

### Why comparing adjacent crossing counts is insufficient

One tempting argument would take the first maximum of the interface counts and decrease it using only its two incident floors. Even with independent crossings and tileable outer remainders this can fail. On a $4\times5$ base number sites by $x+4y$. Take three successive crossing sets
$$
A=\{1,18\},\qquad R=\{0,3,16,19\},\qquad B=\{5,7,12,14\}.
$$
The four floors of a full box have the following horizontal pairs.

| Floor | Pairs |
|---|---|
| 0 | 0–4, 2–3, 5–6, 7–11, 8–9, 10–14, 12–13, 15–19, 16–17 |
| 1 | 2–6, 4–5, 7–11, 8–12, 9–10, 13–17, 14–15 |
| 2 | 1–2, 4–8, 6–10, 9–13, 11–15, 17–18 |
| 3 | 0–1, 2–3, 4–8, 6–10, 9–13, 11–15, 16–17, 18–19 |

The middle two floors admit no move when $A,B$ are fixed. Neither floor contains a flippable square, there is no common pair, and the crossings in $R$ are nonadjacent. A trit at a corner would need the diagonally opposite site to be horizontally matched on both floors. Those four sites are precisely $B$. The last interface, by contrast, has an immediate cut by Theorem 5 since its common pairs and crossings occupy precisely sites 4 through 15, a tileable rectangle.

## 4. The remaining obstruction for an arbitrary box

Take a minimum-volume counterexample and a component containing no cut, using [the induction on volume](../notes/PC4168.md#1-a-reduction-allowing-all-three-axes). Every side has length at least three. For every tiling of this component, simultaneously in all three directions, the following are necessary.

1. The reduced trace has full height. In particular there is a chain of overlapping projected horizontal dominoes spanning every floor, forced under all vertical flips for that direction.
2. At **every** even-area end face the critical matching is nonextendible to a planar perfect matching. More explicitly, its free graph has equally many sites of each color and contains a set of one color with strictly fewer neighbors than sites in the set. This follows by the bipartite matching criterion. The deficiency is at least two. Every even-volume box has at least two axes with even transverse area.
3. At least two critical edges occur at each such end face. An empty matching extends. Any single edge of a rectangular grid of even area with both sides at least two extends as well. Start with a straight tiling along an even direction. A transverse edge is introduced by one flip. For an edge parallel to the straight tiling in the wrong phase, take the adjacent parallel line, flip the pair of dominoes on each side of the desired transverse gap, then flip the two intervening transverse dominoes.
4. At a minimum-vertical representative for a chosen axis, Theorem 5 rules out every augmenting path in every interface graph. Minimization here is a separate choice for each axis.

This yields an equivalent goal for the general proof. In every box with all sides at least three, from every tiling, can one reach a tiling with an extendible critical matching at **one** even-area end face? An affirmative answer gives a cut by Theorem 4 and induction. Conversely connectivity gives a straight tiling parallel to some even-area face. The test is exact for vertical flips. Proving that transverse flips and trits always permit escape from simultaneous matching obstructions is the missing step.

## Verification

The results of Sections 1 and 2 and the general part of Section 3 are deductive. For the numerical example and finite checks run in `code/cuts` with standard Python and assertions enabled

~~~powershell
python -B barrier.py
python -B interface_check.py
python -B trace_check.py
~~~

The first program verifies the original obstruction. The second checks the disjoint path certificate directly on the tiling, including the competing endpoints used in the length bound. The third compares an event-stack reduction to physical slides and deletions, matching repeated copies by order. It also builds independent explicit vertical-flip graphs on small full boxes and checks every component, every forced horizontal domino and every end matching against the formulas. None of the small-box experiments is used as an induction hypothesis.
