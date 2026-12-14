# A height function for boxes with a side of length three

## Results

Every box with a side of length three is $D\times\{0,1,2\}$ for a rectangle $D$ of even area. We give such a tiling a planar height function on the corners of $D$. It is an alternating sum of the three floor heights. The singularities that the vertical dominoes create in each floor cancel, so the sum is an ordinary single-valued function with fixed boundary values.

* Every flip inside a floor and every trit changes the height by $\pm4$ at a single corner. Flips in vertical planes leave it unchanged.
* The height determines a signed perfect matching $m$ of $D$ with values in $\{-1,0,1,2\}$. A cut by a vertical plane can be reached by flips in vertical planes exactly when $m$ vanishes on the edges crossing that plane. If $m$ is an ordinary perfect matching, the height-preserving class already contains a tiling with a cut.
* [Theorem 5](#3-a-thurston-type-reduction) reduces connectivity of **every** box with a side of length three to a push property: in a height class with no cut, some corner can be moved toward a straight planar height function. No bound on the other two sides is assumed.
* [Proposition 6](#4-pushes-at-a-strict-extremum) classifies exactly when a strict local extremum can be pushed within its height class.
* The push property holds for every planar target on every base tested exhaustively. In random samples from larger boxes, all but 5 of 12,772 strict extrema were pushed by a detour within distance two. No purely local version can hold, as Section 5 shows by explicit frozen windows.

The general push property remains open, so this file does not prove the connectivity of all such boxes. Sections 1–4 are deductive. Section 5 reports computations.

## 1. The projected height

Index the sites of $D=[0,L)\times[0,M)$ by their lower left corners and the corners of $D$ by $(i,j)$ with $0\le i\le L$, $0\le j\le M$. Color a site black when $x+y$ is even. A **site-edge** is a pair of adjacent sites. For a tiling $T$ of $D\times\{0,1,2\}$ let $M_z$ be the set of site-edges $e$ whose two cells on floor $z$ form a domino of $T$. Put
$$
m(e)=[e\in M_0]-[e\in M_1]+[e\in M_2].
$$
Each segment of the grid between adjacent corners crosses at most one site-edge. Orient it so that the site on its left is black. For a segment from $p$ to $q$ crossing $e$, require
$$
H(q)-H(p)=1-4m(e),
$$
with $m=0$ for boundary segments. Set $H(0,0)=0$.

**Lemma 1.** $H$ is well defined, and its values on the boundary of $D$ are the same for every tiling.

**Proof.** The four segments around a site $s$ are oriented consistently around it, counterclockwise if $s$ is black and clockwise otherwise. The sum of the prescribed differences around $s$ is $4-4\sum_{e\ni s}m(e)$. Write $h_z(s)=1$ if the cell of $s$ on floor $z$ belongs to a horizontal domino. Then $\sum_{e\ni s}m(e)=h_0-h_1+h_2$. In the column over $s$ a vertical domino covers floors $0,1$ or floors $1,2$, or there is none. These give $0-0+1$, $1-0+0$ and $1-1+1$, always one. So every elementary cycle has zero sum, and $H$ is well defined because $D$ is simply connected. Boundary segments cross no site-edge, so the boundary values do not depend on the tiling. $\square$

Equivalently $H=h_0-h_1+h_2$ for the three planar height functions of the floors. Each of these winds by $\pm4$ around the sites missing from its floor. A vertical domino removes the same site from two consecutive floors, which enter with opposite signs. The two-floor signed height of [the boundary paper](BOUNDARY.md#1-boundary-values-of-the-signed-height) keeps its holes. Three floors is the first case in which they cancel completely.

The identity in the proof says that $m$ is a **signed perfect matching**: $\sum_{e\ni s}m(e)=1$ at every site. Conversely $H$ determines $m$. Planar tilings of $D$ are exactly the signed perfect matchings with values in $\{0,1\}$, and then $H$ is Thurston's height function.

**Lemma 2.** Let $p$ be an interior corner and $Q_p$ the four sites around it.

1. A flip inside one floor, in the square $Q_p$, changes $H$ by $\pm4$ at $p$ and nowhere else.
2. A trit in a $2\times2\times2$ cube over $Q_p$ changes $H$ by $\pm4$ at $p$ and nowhere else.
3. A flip in a vertical plane does not change $H$.
4. An alternating six-cycle in a horizontal $2\times3$ rectangle changes $H$ at its two interior corners by the same amount $\pm4$. One in a vertical $2\times3$ rectangle does not change $H$. Every other six-cycle in the grid lies in a $2\times2\times2$ cube. Its switch is a trit or a composition of two flips, so it changes $H$ at no more than one corner.

**Proof.** For (1), $m$ changes by $\pm1$ on the four sides of $Q_p$ with alternating signs around the square. Write $a,b,c,d$ for the sites of $Q_p$ in cyclic order. A trit on floors $z,z+1$ exchanges, for example, $bc$ on floor $z$, $ab$ on floor $z+1$ and a vertical domino at $d$ for $cd$ on floor $z$, $da$ on floor $z+1$ and a vertical domino at $b$. Since consecutive floors enter $m$ with opposite signs, $m$ changes by $\pm(ab-bc+cd-da)$, again alternating. An alternating change around $p$ changes the differences along the four segments at $p$ by the same amount $\pm4$, which is a change of $H(p)$ alone. For (3), the two horizontal copies of an edge on consecutive floors contribute $+1-1=0$. For (4), a six-cycle that is not planar takes one step in each coordinate direction and back, so it lies in a unit cube of cells. If it misses two antipodal cells it is a trit. If it misses two adjacent cells it contains two parallel adjacent dominoes and is the composition of two flips. A planar six-cycle switch is also the composition of two flips. So (4) follows from (1)–(3). $\square$

The algebra was checked on all $117{,}805$ tilings of the $3\times4$ base and every move between them.

## 2. Height classes and cuts

Call two tilings **height-equivalent** if they are joined by moves that leave $H$ unchanged. Every flip in a vertical plane qualifies. A tiling is **clean** if no edge lies in $M_0\cap M_1$ or $M_1\cap M_2$. Any tiling becomes clean by such flips. In a clean tiling
$$
m(e)=-1\iff e\in M_1,\qquad m(e)=2\iff e\in M_0\cap M_2,
$$
$m(e)=1$ exactly when $e$ lies in one of $M_0,M_2$, and $m(e)=0$ when $e$ lies in none of the three. Call a site **central** if its middle cell is horizontal. Every other site has exactly one horizontal cell, on floor $0$ or $2$. In a clean tiling the edges with $m=1$ form paths and cycles whose interior sites are central, alternating between floors $0$ and $2$. A path consisting of a single edge whose ends are both noncentral can be moved between the outer floors by two vertical flips. As in [MIDDLE](MIDDLE.md#2-height-three-and-the-square-move), call this a slide.

**Lemma 3.** A height class contains a tiling with a cut perpendicular to a side of $D$ at a given line exactly when $m=0$ on every site-edge crossing that line. If $m$ takes only the values $0,1$, so that $H$ is the height function of a planar tiling $P$, the class contains the tiling with $P$ on floor zero and vertical dominoes on floors one and two.

**Proof.** In a clean tiling $m(e)=0$ means that no floor uses $e$. Conversely a cut gives $m=0$, and $m$ is constant on the class. For the second statement a clean tiling has no edge with $m=-1$, so every middle cell is vertical. Every edge with $m=1$ is then a single-edge path between noncentral sites. Slide all of them to floor zero. $\square$

In particular a height class with a nonplanar height contains no tiling whose middle floor is entirely vertical.

## 3. A Thurston-type reduction

Fix a straight planar tiling $P_0$ of $D$ along an even side and let $H_0$ be its height function.

**Push property.** For every tiling $T$ of $D\times\{0,1,2\}$ whose height class contains no tiling with a cut, and every planar height function $G\ne H_T$, there are an interior corner $p$ with $H_T(p)\ne G(p)$ and a height-equivalent $T^\ast$ admitting one move that changes $H$ only at $p$, by $4\operatorname{sign}(G(p)-H_T(p))$.

**Theorem 5.** If the push property holds for the target $G=H_0$ in every rectangle $D$, then the tilings of every even-volume box with a side of length three are connected by flips and trits.

**Proof.** Use induction on volume. Boxes with a side of length one or two are connected, by planar flip connectivity and by [Milet, Proposition 3.12](https://arxiv.org/pdf/1503.04617#page=35). Let $K$ be a component of $D\times\{0,1,2\}$. If $K$ contains a tiling with a cut, it contains every straight tiling by [Lemma 1 of the cut paper](PC4168.md#1-a-reduction-allowing-all-three-axes). That lemma only needs connectivity of the two pieces, which are smaller boxes with a side of length three, one or two.

Suppose instead that $K$ contains no tiling with a cut, and choose $T\in K$ minimizing
$$
\Phi(T)=\sum_p|H_T(p)-H_0(p)|.
$$
If $\Phi(T)=0$, Lemma 3 puts a tiling with a cut at height one in the class of $T$, which lies in $K$. Otherwise the class of $T$ contains no cut, so the push property gives a tiling of $K$ with smaller $\Phi$. Both are contradictions. So every component contains every straight tiling. $\square$

The proof only uses that some tiling of $K$ has smaller $\Phi$. So Theorem 5 also holds if the push property is replaced by a **descent lemma**: for every strict local extremum $p$ of $H_T$, the component of $T$ contains a tiling whose height differs from $H_T$ only at $p$, by four toward the inside. A suitable extremum always exists. Let $\varphi=(H_T-H_0)/4$, which is an integer. If $\max\varphi>0$, take $p$ maximizing $\varphi$ and, among those, maximizing $H_T$. Each neighbor $q$ satisfies $H_T(q)<H_T(p)$. Inside the maximizing set this follows from the choice and from parity. Outside it, $\varphi$ drops by at least one while $H_0$ rises by at most three. So $p$ is a strict local maximum of $H_T$, and lowering $H_T(p)$ by four lowers $\Phi$. The case $\min\varphi<0$ is symmetric. The detour computations of Section 5 test the descent lemma.

## 4. Pushes at a strict extremum

Let $p$ be a strict local maximum of $H_T$. Then the two parallel sides of $Q_p$ whose segments leave $p$ have $m\ge1$ and the other two have $m\le0$. At a strict local minimum the roles of the pairs are exchanged. Call the first pair **hot** and the second **cold**. A push lowers $m$ by one on the hot sides and raises it by one on the cold sides. By Lemma 2 a push at $p$ is a flip or trit in the column over $Q_p$.

**Proposition 6.** Label $Q_p=\{a,b,c,d\}$ cyclically with hot sides $ab$, $dc$ and cold sides $ad$, $bc$. The height class of $T$ contains a tiling with a push at $p$ if and only if the following do not all hold, up to exchanging floors zero and two.

1. $m(ab)=m(dc)=1$, with $ab$ on floor zero and $dc$ on floor two in a clean representative.
2. Neither hot side can slide: $a,b$ are not both noncentral and $c,d$ are not both noncentral.
3. Either both cold sides have $m=0$, or exactly one has $m=-1$, and then the two sites of $Q_p$ not on that side are central.

**Proof.** If a hot side has $m=2$ it lies on both outer floors, so the hot sides share a floor and a planar flip applies. The same holds if both hot sides lie on one outer floor, possibly after a slide. Otherwise suppose (1) and (2). The cold sides are on no outer floor. If both lie in $M_1$, flip the middle floor. Suppose only $ad\in M_1$. The trit on floors $0,1$ exchanging $ab$, $ad$ and a vertical domino at $c$ needs $c$ to be noncentral, and then $c$ goes down since its floor-two cell is used by $dc$. The trit on floors $1,2$ with $ad$, $dc$ and a vertical domino at $b$ needs $b$ noncentral. This proves that a push exists whenever the conditions fail.

Conversely, assume all three conditions. In a height class the central sites and their middle partners are fixed, and the floor of an $m=1$ edge changes only by slides. A doubled edge on a side of $Q_p$ would need both ends to be noncentral with vertical dominoes in the same direction, which (1) and (2) exclude. Doubling an edge leaving $Q_p$ only removes cells from the column. Hence in every member of the class the only edge of $Q_p$ on floor zero is $ab$, the only one on floor two is $dc$, and the edges on floor one are the cold sides with $m=-1$. No floor has two parallel sides, and the trits listed above are the only candidates. Each needs a noncentral site that (3) makes central. $\square$

So the obstruction at a single corner is the alternation of the outer floors along the paths of $m=1$ edges. It cannot be removed without changing the height somewhere. All 40 failures printed by the $4\times4$ run of Section 5 have exactly this form. In 36 both cold sides have $m=0$. In the other 4 one cold side has $m=-1$ and all four sites are central.

## 5. Computations

All programs use only the standard library. Here a class is a height class as defined above. The first table enumerates every tiling and every class. A class "with a cut" contains some tiling with a cut in any of the three directions.

| Base $D$ | Tilings | Height classes | Classes without cut | Push property fails |
|---|---:|---:|---:|---:|
| $2\times4$ | 1,845 | 59 | 2 | 0 |
| $2\times6$ | 112,485 | 763 | 2 | 0 |
| $2\times8$ | 6,895,792 | 9,922 | 2 | 0 |
| $3\times4$ | 117,805 | 1,401 | 146 | 0 |
| $4\times4$ | 10,885,344 | 34,112 | 6,648 | 0 |

The last column tests **every** planar target $G$, not only $H_0$. Every class with a planar height contains a cut, as Lemma 3 predicts.

**A fixed corner is not enough.** The $4\times4$ base has 41,953,560 pairs of a tiling and a strict local extremum of its height. Of these, 40,567,240 admit a push by a single move, and 1,298,336 more after height-preserving moves. Of the remaining 87,984 pairs, 81,952 lie in classes with a cut. The other **6,032** cannot be pushed within their height class although the class contains no cut. For the extremum of Section 3 chosen against $H_0$, 15,042 tilings fail in the same sense, counting classes with and without a cut. On the $3\times4$ base all 260 failures occur in classes with a cut. Thus the push property must sometimes use a corner other than a prescribed extremum, or a longer detour.

**Detours in larger boxes.** Random tilings of $8\times8$, $10\times10$ and $7\times12$ bases were sampled by a Markov chain of flips and trits. For each strict local extremum we searched for a move sequence inside the window of sites within distance $r$ of $Q_p$ that changes $H$ only at $p$, by four, in the correct direction.

| Base | Samples | Strict extrema | $r=0$ | $r=1$ | $r=2$ | None |
|---|---:|---:|---:|---:|---:|---:|
| $8\times8$ | 300 | 4,819 | 4,494 | 325 | 0 | 0 |
| $10\times10$ | 150 | 3,768 | 3,503 | 263 | 2 | 0 |
| $7\times12$ | 200 | 4,185 | 3,886 | 292 | 2 | 5 |

"None" means that no detour was found within distance two, with the search stopped at 300,000 states per window. The windows are clipped by the walls of the box. For the first of the five 7×12 cases, an exhaustive search of the distance-one window (30,508 states) finds no detour, and that tiling has a cut. The other four were not examined further.

**No local lemma.** Freeze every cell of a $4\times4$ window except the column over $Q_p$ and the cells its dominoes reach. Of the 99,680 column configurations, 4,192 have $m\ge1$ on the two sides of $Q_p$ parallel to the first axis and $m\le0$ on the other two. Up to a quarter turn this is the form of every strict extremum at $p$. Of these 2,784 can be pushed inside the column and 876 using the attached cells. The remaining **532** admit no detour at all inside the window. Since the frozen cells may be matched outward in a real box, a proof of the push property must use the continuation of these dominoes beyond any fixed radius.

### Reproduction

* [height3.rs](height3.rs) is a standalone Rust program. Compile it with `rustc -O height3.rs -o height3.exe`. It enumerates the tilings of $L\times M\times3$, computes $H$, and has two modes. `height3 L M` tests every strict local extremum of every tiling and prints the counts quoted under "A fixed corner is not enough". `height3 L M fibre` partitions the tilings into height classes and tests the push property for every planar target, giving the first table. On one core the $4\times4$ base takes about 25 minutes in the first mode and 12 minutes in the second.
* [detour.py](detour.py) and [random_test.py](random_test.py) run the window searches. `python random_test.py L M samples seed 2` prints the radius counts.
* [frozen.py](frozen.py) runs the frozen-window count.

## 6. What remains

Theorem 5 replaces a three-dimensional question by a two-dimensional descent. The positions of central sites, their middle partners and the values of $m$ are visible in the plane. The only hidden data is the alternation of the outer floors along paths of $m=1$ edges, and Proposition 6 shows that this is exactly what blocks a push at an extremum. A proof of the push property must therefore show that, in a class without a cut, an unpushable extremum forces a pushable corner elsewhere. A natural route is to follow the alternating path through a hot side to its end, in the manner of the diagonal walks of [MIDDLE](MIDDLE.md#3-diagonal-motion).
