# A height function for boxes with a side of length three

## Results

**Every even-volume box with a side of length three is connected by flips and trits.** A self-contained write-up of the proof is [paper/connectivity-3xMxN.pdf](../paper/connectivity-3xMxN.pdf). The proof of [Theorem 17 and Corollary 18](#the-straight-target-in-every-rectangle) uses one straight planar target. A maximum of the absolute height discrepancy selects a window of $14\times14$ sites, independent of both side lengths. Four Boolean proofs rule out the absence of a push in that window. [straight_window.py](../code/height3/straight_window.py) checks them using only the Python standard library.

The stronger statement for every planar target fails. [Proposition 16](#a-counterexample-to-conjecture-13) gives a cut-free counterexample to the witness-pair conjecture on every even-area base with both sides at least ten.

**Relation to the literature.** The survey of [Klivans and Saldanha (2025)](https://arxiv.org/abs/2507.22625) lists connectivity of boxes by flips and trits as open (Question 4.3): "Even for these nicest of regions, the question of connectedness remains open." [Milet and Saldanha](https://arxiv.org/abs/1404.6509) proved connectivity for regions with two identical floors, which include the boxes with a side of length two. A search in December 2026 found no earlier result for boxes with a side of length three. Theorem 17 rests on a computer-assisted step and has not yet been reviewed outside this repository.

Every box with a side of length three is $D\times\{0,1,2\}$ for a rectangle $D$ of even area. We give such a tiling a planar height function on the corners of $D$. It is an alternating sum of the three floor heights. The singularities that the vertical dominoes create in each floor cancel, so the sum is an ordinary single-valued function with fixed boundary values.

* Every flip inside a floor and every trit changes the height by $\pm4$ at a single corner. Flips in vertical planes leave it unchanged.
* The height determines a signed perfect matching $m$ of $D$ with values in $\{-1,0,1,2\}$. A cut by a vertical plane can be reached by flips in vertical planes exactly when $m$ vanishes on the edges crossing that plane. If $m$ is an ordinary perfect matching, the height-preserving class already contains a tiling with a cut.
* [Theorem 5](#3-a-thurston-type-reduction) reduces connectivity of **every** box with a side of length three to a push property: in a height class with no cut, some corner can be moved toward a straight planar height function. No bound on the other two sides is assumed.
* [Proposition 6](#4-pushes-at-a-strict-extremum) classifies exactly when a strict local extremum can be pushed within its height class.
* [Proposition 7](#5-height-classes-in-the-plane) describes every height class by planar data: the matching $m$ and the floors of the strands of $m=1$ edges. Whether a corner can be pushed within its class is then decided in the column over its square, and whether the class contains a cut is decided by Lemma 3 and a matching condition.
* [Theorem 10](#6-steep-edges-and-witness-pairs) removes the target. A class has the push property for every planar target exactly when it has a **witness pair**: two corners whose height difference exceeds every planar one, where the upper corner can be lowered and the lower one raised, or lies on the boundary. Across an edge with $m\in\{-1,2\}$ the height jumps by at least five, which no planar height function does, so such a steep edge gives a witness pair when its ends can be pushed. Propositions 11 and 11′ decide this by inspecting the two sides of the edge.
* [Theorem 14](#strips-of-every-length) proves the witness-pair conjecture for every base with a side of length at most five, for all lengths of the other side at once. Pushes are decided by the four sites of a square, and planar distances between nearby corners by their positions. So a witness pair at most two steps apart is a local pattern. A finite search over rows then shows that no class avoids it. With Theorems 5 and 10 this reproves the connectivity of the $3\times3\times N$, $3\times4\times N$ and $3\times5\times N$ boxes, which [the cut paper](../notes/PC4168.md) proved by other means.
* The push property holds for every planar target on every base tested by enumerating tilings. The witness-pair conjecture holds in every height class of every base tested by enumerating classes directly, up to $18{,}723{,}483$ classes on the $4\times6$ base, always with the two corners at most two steps apart. It also holds in all $8{,}951{,}508$ classes of the $6\times6$ base whose clean tilings have only central sites. Every cut-free class sampled from bases up to $30\times30$ has a witness steep edge. A stronger steep-edge conjecture from an earlier version of this file is false: on the $4\times6$ base 36 classes without a cut have no witness steep edge.

Sections 1–6 give the reductions. Section 7 gives the finite searches, the counterexample and the proof for the straight target.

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

Equivalently $H=h_0-h_1+h_2$ for the three planar height functions of the floors. Each of these winds by $\pm4$ around the sites missing from its floor. A vertical domino removes the same site from two consecutive floors, which enter with opposite signs. The two-floor signed height of [the boundary paper](../notes/BOUNDARY.md#1-boundary-values-of-the-signed-height) keeps its holes. Three floors is the first case in which they cancel completely.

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
$m(e)=1$ exactly when $e$ lies in one of $M_0,M_2$, and $m(e)=0$ when $e$ lies in none of the three. Call a site **central** if its middle cell is horizontal. Every other site has exactly one horizontal cell, on floor $0$ or $2$. In a clean tiling the edges with $m=1$ form paths and cycles whose interior sites are central, alternating between floors $0$ and $2$. A path consisting of a single edge whose ends are both noncentral can be moved between the outer floors by two vertical flips. As in [MIDDLE](../notes/MIDDLE.md#2-height-three-and-the-square-move), call this a slide.

**Lemma 3.** A height class contains a tiling with a cut perpendicular to a side of $D$ at a given line exactly when $m=0$ on every site-edge crossing that line. If $m$ takes only the values $0,1$, so that $H$ is the height function of a planar tiling $P$, the class contains the tiling with $P$ on floor zero and vertical dominoes on floors one and two.

**Proof.** In a clean tiling $m(e)=0$ means that no floor uses $e$. Conversely a cut gives $m=0$, and $m$ is constant on the class. For the second statement a clean tiling has no edge with $m=-1$, so every middle cell is vertical. Every edge with $m=1$ is then a single-edge path between noncentral sites. Slide all of them to floor zero. $\square$

In particular a height class with a nonplanar height contains no tiling whose middle floor is entirely vertical.

## 3. A Thurston-type reduction

Fix a straight planar tiling $P_0$ of $D$ along an even side and let $H_0$ be its height function.

**Push property.** For every tiling $T$ of $D\times\{0,1,2\}$ whose height class contains no tiling with a cut, and every planar height function $G\ne H_T$, there are an interior corner $p$ with $H_T(p)\ne G(p)$ and a height-equivalent $T^\ast$ admitting one move that changes $H$ only at $p$, by $4\operatorname{sign}(G(p)-H_T(p))$.

**Theorem 5.** If the push property holds for the target $G=H_0$ in every rectangle $D$, then the tilings of every even-volume box with a side of length three are connected by flips and trits.

**Proof.** Use induction on volume. Boxes with a side of length one or two are connected, by planar flip connectivity and by [Milet, Proposition 3.12](https://arxiv.org/pdf/1503.04617#page=35). Let $K$ be a component of $D\times\{0,1,2\}$. If $K$ contains a tiling with a cut, it contains every straight tiling by [Lemma 1 of the cut paper](../notes/PC4168.md#1-a-reduction-allowing-all-three-axes). That lemma only needs connectivity of the two pieces, which are smaller boxes with a side of length three, one or two.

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

So the obstruction at a single corner is the alternation of the outer floors along the paths of $m=1$ edges. It cannot be removed without changing the height somewhere. All 40 failures printed by the $4\times4$ run of Section 7 have exactly this form. In 36 both cold sides have $m=0$. In the other 4 one cold side has $m=-1$ and all four sites are central.

## 5. Height classes in the plane

In a clean tiling every site has one of three columns. A central site has horizontal cells on all three floors. A **U-site** has a vertical domino on floors one and two and a horizontal cell on floor zero. A **W-site** has a vertical domino on floors zero and one and a horizontal cell on floor two. Take the edges of $M_0$ and $M_2$ together, counting an edge of $M_0\cap M_2$ twice. A central site meets two of them and any other site meets one. So they form disjoint paths and cycles, the **strands**. The inner sites of a path and all sites of a cycle are central, the ends of a path are U- or W-sites, and the floors alternate along every strand. A strand with a single edge joins two U-sites or two W-sites, and a slide moves it to the other outer floor.

**Proposition 7.** Two clean tilings are height-equivalent if and only if they have the same $m$ and put every strand with more than one edge on the same floors. Every tiling in a height class arises from a clean one by merging disjoint pairs of adjacent U-sites, or of adjacent W-sites, into two stacked horizontal dominoes.

**Proof.** By Lemma 2 the moves that preserve $H$ are the flips in vertical planes. A clean tiling has no two horizontal dominoes stacked on consecutive floors, so such a flip merges two adjacent sites of the same kind. A merged pair can be split again. If the pair is a single-edge strand, its edge also lies on the third floor, and splitting the other two floors is a slide. A merged site has no vertical domino, so it takes part in no other flip in a vertical plane. Hence the clean tilings of a class are related by slides, which keep $m$ and the floors of the longer strands. Conversely, $m$ determines $M_1=\{m=-1\}$ and the strands, so two clean tilings with the same $m$ and the same floors on the longer strands differ only by slides. $\square$

Proposition 7 lists the height classes directly, as clean tilings with every single-edge strand on floor zero, without enumerating tilings. This reproduces every class count of Section 7.

**Proposition 8.** A corner $p$ can be pushed in a given direction from some tiling of its class if and only if a flip or trit in the column over $Q_p$ does so in a tiling obtained from one clean tiling of the class by choosing the floors of the single-edge strands with an end in $Q_p$ and merging pairs of adjacent sites of $Q_p$.

**Proof.** By Lemma 2 a push at $p$ is a flip or trit in the column over $Q_p$, and by Proposition 7 every tiling of the class arises from a clean one by slides and merges. A slide of a strand away from $Q_p$ does not change the column. A merge of a site of $Q_p$ with a site outside replaces a vertical domino of the column by dominoes leaving it, which cannot create a move inside the column. $\square$

This criterion agrees with a search over all height-preserving moves, for every corner and direction, in all 1,401 classes of the $3\times4$ base.

**Proposition 9.** A height class contains a tiling with a cut between floors zero and one if and only if the grid graph has a perfect matching on the following sites: the W-ends of the strands with more than one edge, and both ends of every single-edge strand. The same holds for floors one and two with U-ends.

**Proof.** The cut means that no vertical domino lies on floors zero and one. By Proposition 7 these dominoes sit at the unmerged W-sites of a clean tiling. So the cut exists if and only if, for some choice of floors of the single-edge strands, the W-sites can be paired by adjacency. Adding the single-edge strands left on floor zero as pairs gives a perfect matching of the sites in the statement. Conversely, put every single-edge strand on floor two and merge along the matching. $\square$

With Lemma 3 this decides from $m$ and the strands whether a class contains a cut.

## 6. Steep edges and witness pairs

Give each unit step between adjacent corners the **weight** $1$ if planar height functions change by $+1$ or $-3$ along it, and $3$ if they change by $-1$ or $+3$. For corners $a,b$ let $d(b,a)$ be the least total weight of a lattice path from $b$ to $a$. Every planar height function satisfies $G(a)-G(b)\le d(b,a)$. Call $a,b$ a **witness pair** if they are not both on the boundary, $H(a)-H(b)>d(b,a)$, $a$ lies on the boundary or can be lowered within the class, and $b$ lies on the boundary or can be raised within the class.

**Theorem 10.** Let a height class have a nonplanar height $H$. The following are equivalent.

1. For every planar height function $G$ with the boundary values of $H$, some tiling of the class admits a move that changes $H$ at a single interior corner $p$ by $4\operatorname{sign}(G(p)-H(p))$, with $G(p)\ne H(p)$.
2. The class has a witness pair.

So if every height class without a cut has a witness pair, the push property holds for every planar target, and by Theorem 5 every even-volume box with a side of length three is connected by flips and trits.

**Proof.** Let $a,b$ be a witness pair and $G$ a planar height function with the boundary values of $H$. Then $G(a)-G(b)\le d(b,a)<H(a)-H(b)$, so $H(a)>G(a)$ or $H(b)<G(b)$. That end is interior because $G=H$ on the boundary, and it can be pushed toward $G$.

Conversely, suppose there is no witness pair. Let $A$ be the set of corners that lie on the boundary or can be lowered, and put $G(x)=\max_{a\in A}\bigl(H(a)-d(x,a)\bigr)$. By the triangle inequality each function $x\mapsto H(a)-d(x,a)$ rises by at most the weight along every step, and so does $G$. Fix a planar height function $\pi$. Every step changes $H$ by $1-4m\equiv1$ modulo four in the orientation where planar heights change by $+1$ or $-3$, so $H\equiv\pi$ modulo four. Every weight is congruent modulo four to the planar changes along its step, so $d(x,a)\equiv\pi(a)-\pi(x)$. Hence $H(a)-d(x,a)\equiv\pi(x)$ for every $a$, and $G\equiv\pi$ modulo four. A function with both properties changes by $+1$ or $-3$ along every step in that orientation. Taking $a=x$ shows $G\ge H$ on $A$. If $b$ lies on the boundary or can be raised, then $H(a)-d(b,a)\le H(b)$ for every $a\in A$. For $a=b$ this is clear. If $a,b$ both lie on the boundary it holds because $H$ agrees there with any planar height function. Otherwise it holds because there is no witness pair. Hence $G=H$ on the boundary, and by Thurston's theorem $G$ is the height function of a tiling of $D$. It differs from $H$ because $H$ is not planar. Every corner that can be lowered has $G\ge H$, and every corner that can be raised has $G\le H$, so no move pushes $H$ toward $G$. $\square$

Call a site-edge **steep** if $m(e)\in\{-1,2\}$. In a clean tiling the steep edges are the middle-floor dominoes and the edges of $M_0\cap M_2$. Across a steep edge $H$ jumps by $5$ or $7$, while the weight of a single step is $1$ or $3$. A class has a nonplanar height exactly when it has a steep edge, and by Lemma 3 a class without steep edges contains a cut. A steep edge has an upper and a lower end, the corners of the segment crossing it, and these always satisfy $H(a)-H(b)>d(b,a)$. Call the steep edge a **witness** if its ends form a witness pair.

A push changes $m$ by one on the four sides of its square, and $m$ never leaves $\{-1,0,1,2\}$. So the lower end of a steep edge can never be lowered, and its upper end can never be raised. In particular steep edges that meet end to end cannot be pushed where they meet.

For a middle-floor domino $f=ss'$, lowering the upper end and raising the lower end both raise $m(f)$ to zero, which removes $f$ from floor one. They take place in the two squares containing $f$, one on each side. For such a square write $t,t'$ for its sites adjacent to $s,s'$. A noncentral site **can be made** a U-site if it is one or ends a single-edge strand, and similarly for W-sites.

**Proposition 11.** The corner of such a square can be pushed in the direction that removes $f$ if and only if one of the following holds.

* (a) $tt'$ is a middle-floor domino, or $t,t'$ are noncentral and can be made the same kind at once.
* (b) $st$ and $s't'$ both lie on floor zero, or both on floor two.
* (c) $st$ lies on floor zero and $t'$ can be made a W-site, or $s't'$ lies on floor zero and $t$ can be made a W-site, or one of the same two statements holds with floor two and U-sites.

**Proof.** The push raises $m$ by one on $f$ and $tt'$ and lowers it by one on $st$ and $s't'$. Since $m(f)=-1$, every tiling of the class has $f$ on floor one and on no other floor. A flip on floor one must exchange $f,tt'$ for $st,s't'$, so it needs $tt'$ on floor one: a middle-floor domino or a merged pair, which is (a). A flip on an outer floor must exchange $st,s't'$ for $f,tt'$, which is (b). A trit turns one domino on each of two adjacent floors and moves a vertical domino to the opposite corner of the cube. The cube of any trit at this corner contains the cells of $s,s'$ on floor one. These are covered by $f$, so $f$ is one of the three dominoes of the trit, and the trit turns it into $s't'$ or $st$. On floors zero and one it then exchanges $f$, $st$ on floor zero and a vertical domino at $t'$ for $s't'$ on floor one, $tt'$ on floor zero and a vertical domino at $s$, or the same with $s,t$ and $s',t'$ exchanged. Floors one and two are symmetric, which gives (c). The edge $st$ belongs to the strand through the central site $s$, so it lies on the same floor in every tiling of the class. Merges at other sites only remove cells from the column. $\square$

The other steep edges are the edges $e=st$ of $M_0\cap M_2$. Here $s,t$ are central and their middle partners lie elsewhere. Lowering the upper end and raising the lower end both lower $m(e)$ to one. For a square on one side of $e$ write $s',t'$ for its sites adjacent to $s,t$.

**Proposition 11′.** The corner of such a square can be pushed in the direction that lowers $m(e)$ if and only if one of the following holds.

* (a′) $ss'$ and $tt'$ are both middle-floor dominoes.
* (b′) $m(s't')\ge1$, or $s',t'$ are noncentral and can be made the same kind at once.
* (c′) $tt'$ is a middle-floor domino and $s'$ is noncentral, or $ss'$ is a middle-floor domino and $t'$ is noncentral.

**Proof.** The push lowers $m$ by one on $e$ and $s't'$ and raises it on $ss'$ and $tt'$. In every tiling of the class $e$ lies on floors zero and two, and the middle cells of $s,t$ are covered by their middle partners. A flip on floor one must exchange $ss',tt'$ for $e,s't'$, which is (a′). A flip on floor zero or two must exchange $e,s't'$ for $ss',tt'$. So it needs $s't'$ on that floor: an edge of a strand, which may lie on either outer floor since $e$ lies on both, or a merged pair, which is (b′). A trit on floors zero and one contains $e$ in its cube, so it turns $e$. It exchanges $e$ on floor zero, $tt'$ on floor one and a vertical domino at $s'$ for $ss'$ on floor zero, $s't'$ on floor one and a vertical domino at $t$, or the same with $s,t$ exchanged. This needs $tt'$ on floor one and a W-site at $s'$. Floors one and two give the same with a U-site, which is (c′). $\square$

Both criteria agree with Proposition 8 on every side of every steep edge: in all cut-free classes of the $3\times4$ and $4\times4$ bases for middle-floor dominoes, and in all nonplanar classes of the $3\times4$ and $4\times4$ bases for edges of $M_0\cap M_2$. A steep edge is a witness exactly when each of its two sides satisfies the criterion or lies on the boundary. So whether a class has a steep witness is decided without any search.

**Corollary 12.** If no site other than $s,s'$ within distance two of $s$ or $s'$ is central, the middle-floor domino $ss'$ is a witness. In particular every class with exactly one middle-floor domino has a witness.

**Proof.** On each side $t,t'$ are noncentral. If they can be made the same kind, (a) applies. Otherwise one is a U-site, one is a W-site, and both end strands with more than one edge, so the strand neighbor of each is central. Say $t$ is the U-site. Its neighbor on floor zero is central and within distance two of $s$, so it is $s$. Hence $st$ lies on floor zero, $t'$ is a W-site, and (c) applies. The case where $t$ is the W-site is the same with floor two. $\square$

**Conjecture 13 (witness-pair conjecture, refuted by Proposition 16).** Every height class with a nonplanar height has a witness pair.

Theorem 10 makes this equivalent to requiring the push property for every planar target in every class with a nonplanar height. Theorem 5 needs only one target.

An earlier version of this file conjectured more: that every class without a cut has a witness steep edge. That fails. Most classes have one, and Propositions 11 and 11′ find it, but two kinds of exception occur.

Middle-floor dominoes alone do not suffice. On the $3\times8$ base, 16 classes without a cut have no middle-floor witness. A search over all tilings of each class confirms that it has no cut. In each of them the witness is an edge of $M_0\cap M_2$ whose lower end lies on the wall of the box. Here is one, row $y=7$ at the top. Each site shows its kind and then the directions of its cells on floors zero, one and two, with a dot for a vertical cell.

```
U>··  U<··  Uv··
W··v  W··v  U^··
Cv>^  C><^  U<··
U^··  Cv>v  Cv<v
W··v  C^>^  C^<^
Cv>^  Cv<>  W··<
U^··  U^··  Uv··
U>··  U<··  U^··
```

The four central sites at $x=1,2$, $y=3,4$ carry two horizontal middle-floor dominoes, and on floors zero and two the same two vertical dominoes. The height at their common corner $(2,4)$ is $8$. A flip on floor zero lowers it, so the inner side of each middle-floor domino is good, but both outer sides are bad. The edge between $(2,3)$ and $(2,4)$, stacked on floors zero and two, is a witness: its upper end is $(2,4)$ and its lower end lies on the wall.

Steep edges do not suffice either. On the $4\times6$ base, 36 classes without a cut have no witness steep edge. A search over all tilings of each class, which have between 4 and 36 members, confirms both facts. Here is one, with its height function, row $y=5$ and $j=6$ at the top.

```
W··v  U>··  U<··  W··v          0   1   0   1   0
Cv>^  C><>  C<><  Cv<^         -1   2   3   2  -1
U^··  Cv>v  Cv<v  U^··          0  -3  -4  -3   0
W··v  C^>^  C^<^  W··v         -1  -2  -9  -2  -1
Cv>^  C><>  C<><  Cv<^          0  -3  -4  -3   0
U^··  U>··  U<··  U^··         -1   2   3   2  -1
                                0   1   0   1   0
```

The same block of four central sites now sits around a pit of height $-9$ at the corner $(2,3)$, and all four edges at the pit cross steep site-edges. A flip on floor one raises the pit, but none of the four upper ends can be lowered. Two of them, $(2,2)$ and $(2,4)$, are also lower ends of steep edges from $(2,1)$ and $(2,5)$. The class still has witness pairs two steps apart. One is the wall corner $(0,3)$ with the pit, where $H(0,3)-H(2,3)=8>4=d$. Another is $(2,1)$ with the pit, since $(2,1)$ can be lowered and $H(2,1)-H(2,3)=12>4$. In 16 of the 36 classes $H(2,1)=H(2,5)=-1$. There no chain of steep edges leads from a corner that can be lowered to one that can be raised, and the shortest witness pairs combine a steep edge with an ordinary one.

Corollary 12 shows that in a class without a witness steep edge every middle-floor domino has another central site within distance two.

## 7. Computations

The proof checkers use only the Python standard library. Here a class is a height class as defined above. The first table enumerates every tiling and every class. A class "with a cut" contains some tiling with a cut in any of the three directions.

| Base $D$ | Tilings | Height classes | Classes without cut | Push property fails |
|---|---:|---:|---:|---:|
| $2\times4$ | 1,845 | 59 | 2 | 0 |
| $2\times6$ | 112,485 | 763 | 2 | 0 |
| $2\times8$ | 6,895,792 | 9,922 | 2 | 0 |
| $3\times4$ | 117,805 | 1,401 | 146 | 0 |
| $4\times4$ | 10,885,344 | 34,112 | 6,648 | 0 |
| $3\times6$ | 64,647,289 | 111,553 | 17,550 | 0 |

The last column tests **every** planar target $G$, not only $H_0$. Every class with a planar height contains a cut, as Lemma 3 predicts.

**A fixed corner is not enough.** The $4\times4$ base has 41,953,560 pairs of a tiling and a strict local extremum of its height. Of these, 40,567,240 admit a push by a single move, and 1,298,336 more after height-preserving moves. Of the remaining 87,984 pairs, 81,952 lie in classes with a cut. The other **6,032** cannot be pushed within their height class although the class contains no cut. For the extremum of Section 3 chosen against $H_0$, 15,042 tilings fail in the same sense, counting classes with and without a cut. On the $3\times4$ base all 260 failures occur in classes with a cut. Thus the push property must sometimes use a corner other than a prescribed extremum, or a longer detour.

**Detours in larger boxes.** Random tilings of $8\times8$, $10\times10$ and $7\times12$ bases were sampled by a Markov chain of flips and trits. For each strict local extremum we searched for a move sequence inside the window of sites within distance $r$ of $Q_p$ that changes $H$ only at $p$, by four, in the correct direction.

| Base | Samples | Strict extrema | $r=0$ | $r=1$ | $r=2$ | None |
|---|---:|---:|---:|---:|---:|---:|
| $8\times8$ | 300 | 4,819 | 4,494 | 325 | 0 | 0 |
| $10\times10$ | 150 | 3,768 | 3,503 | 263 | 2 | 0 |
| $7\times12$ | 200 | 4,185 | 3,886 | 292 | 2 | 5 |

"None" means that no detour was found within distance two, with the search stopped at 300,000 states per window. The windows are clipped by the walls of the box. For the first of the five 7×12 cases, an exhaustive search of the distance-one window (30,508 states) finds no detour, and that tiling has a cut. The other four were not examined further.

**Frozen configurations at a prescribed corner.** Freeze every cell of a $4\times4$ window except the column over $Q_p$ and the cells its dominoes reach. Of the 99,680 column configurations, 4,192 have $m\ge1$ on the two sides of $Q_p$ parallel to the first axis and $m\le0$ on the other two. Up to a quarter turn this is the form of every strict extremum at $p$. Of these 2,784 can be pushed inside the column and 876 using the attached cells. The remaining **532** admit no detour at all inside the window. This test does not allow the choice of a different corner as in Theorem 17.

**Witnesses in every class.** The next table lists the height classes directly by Proposition 7, one clean tiling per class with every single-edge strand on floor zero. The class counts agree with the first table wherever both exist. Steep edges are tested with Propositions 11 and 11′. Each class without a witness steep edge is tested for cuts with Lemma 3 and Proposition 9, and every pair of its corners is tested with Proposition 8.

| Base $D$ | Height classes | Nonplanar classes | No middle-floor witness | No witness steep edge | Of these, without a cut | Witness pair |
|---|---:|---:|---:|---:|---:|---|
| $2\times4$ | 59 | 54 | 0 | 0 | – | – |
| $2\times6$ | 763 | 750 | 0 | 0 | – | – |
| $2\times8$ | 9,922 | 9,888 | 0 | 0 | – | – |
| $2\times10$ | 129,197 | 129,108 | 0 | 0 | – | – |
| $3\times4$ | 1,401 | 1,390 | 0 | 0 | – | – |
| $3\times6$ | 111,553 | 111,512 | 0 | 0 | – | – |
| $3\times8$ | 8,972,273 | 8,972,120 | 32 | 0 | – | – |
| $4\times4$ | 34,112 | 34,076 | 2 | 2 | 0 | all, at distance 2 |
| $4\times5$ | 786,283 | 786,188 | 30 | 26 | 0 | all, at distance 2 |
| $4\times6$ | 18,723,483 | 18,723,202 | 727 | 266 | 36 | all, at distance 2 |

So Conjecture 13 holds in every class of every base in the table, with or without a cut, and the two corners are never more than two steps apart. Of the classes without a middle-floor witness, 16 on $3\times8$ and 302 on $4\times6$ are cut-free classes with a witness edge of $M_0\cap M_2$. In every class of these two bases without a middle-floor witness, Propositions 11′ and 8 agree on whether a witness steep edge exists. For the 16 cut-free classes of $3\times8$ and the 36 of $4\times6$, a search over all tilings of each class confirmed the absence of a cut, the absence of a middle-floor or steep witness respectively, and the push property for every planar target. The classes with a cut and no middle-floor witness have cuts between both pairs of floors on the $4\times4$ and $4\times5$ bases. On the $3\times8$ base 16 of them, and on the $4\times6$ base 78, have a cut between only one pair of floors.

Call a side of a middle-floor domino **bad** if its square lies inside $D$ and Proposition 11 fails for it. On the $3\times4$, $3\times6$, $2\times10$, $4\times4$ and $4\times5$ bases every class has at most as many bad sides as middle-floor dominoes, with equality exactly in the classes without a middle-floor witness. Single dominoes with two bad sides still occur, for example in 17,238 classes of the $4\times5$ base. Counting middle-floor sides alone cannot produce a witness, since in the 16 classes of $3\times8$ every middle-floor domino has a bad side. Extremal choices fail too. The steep edge with the highest upper end is not a witness in 72 of the 6,648 cut-free classes of the $4\times4$ base. No pair maximizing $H(a)-H(b)-d(b,a)$ is a witness pair in 152 of the 187,086 cut-free classes of the $4\times5$ base. Restricting the target does not rescue the extremal corner of Section 3, the corner maximizing $H-G$ and then $H$, or its counterpart at the minimum. In 68 of the 6,648 cut-free classes of the $4\times4$ base neither can be pushed toward $G$ for any planar $G$ minimizing $\sum|H-G|$, although another corner always can. Nor can a proof stay on one side of the target. In 28 of these classes some planar $G$ lies below $H$ somewhere while no corner with $H>G$ can be lowered.

### Strips of every length

For a base $L\times M$ with $L$ fixed, a finite search decides for all $M$ at once whether every class with a nonplanar height has a witness pair whose corners are at most $r\le2$ steps apart. Two facts make this possible.

* By Proposition 8, the directions in which a corner can be pushed depend only on the site states of its square in the clean tiling of Proposition 7 with single-edge strands on floor zero, and on which of these sites end single-edge strands. These are determined by the two rows of sites on each side of the corner.
* For corners at most two steps apart, $d(b,a)$ depends only on their positions. Around a site a planar height function changes by $+1,+1,+1,-3$ in one direction of travel, so all four steps in that direction have weight one. If $a,b$ are opposite corners of a site, the path between them in that direction has weight $2$, the least possible for two steps. If they lie two steps apart on a line, the straight path has weight $1+3=4$ and every other path has at least four steps. If they are adjacent, the step has weight at most three and every other path has at least three steps.

Read the clean tiling row by row. Placing row $j$ determines the heights and push directions on the line $y=j-1$. As far as later rows are concerned, a partial tiling is described by the parity of $j$, rows $j-1$ and $j$, which of their U-sites end single-edge strands, the heights and push directions on the last two determined lines, and whether some site so far is central. A class has a nonplanar height exactly when its clean tiling has a central site, since steep edges join central sites and every central site lies on a middle-floor domino. There are finitely many such descriptions, since a step changes $H$ by at most seven and the height at the left end of a line depends only on its parity. A partial tiling is discarded as soon as both corners of a witness pair within distance $r$ are determined. A class of any length with a central site and no such pair is then a path in a finite graph, from a first row to a last row with no cell pointing up. [strip.py](../code/height3/strip.py) searches this graph.

With nothing discarded the search reproduces the class counts of the table above for the $2\times8$, $3\times6$ and $4\times5$ bases. Adjacent corners with $H(a)-H(b)>d(b,a)$ are the ends of a steep edge, so with $r=1$ the search keeps the classes without a witness steep edge. It keeps 2, 26 and 266 nonplanar classes on the $4\times4$, $4\times5$ and $4\times6$ bases and none on $3\times8$, the counts in the table above. On the $5\times4$ base it keeps 26, as on $4\times5$. The local push test [localpush.py](../code/height3/localpush.py) agrees with Proposition 8 on all 8,406 interior corners of the classes of the $3\times4$ base, all 307,008 of the $4\times4$ base and 943,056 corners of a tenth of the classes of the $4\times5$ base. Before each run, strip.py checks its local value of $d$ against the full one for every pair within distance two on bases of its width and lengths two to ten.

**Theorem 14 (computer-assisted).** If a side of $D$ has length at most five, every height class with a nonplanar height has a witness pair whose corners are at most two steps apart. If that side has length at most three, the class has a witness steep edge.

A symmetry of $D$ maps height classes to height classes and witness pairs to witness pairs, possibly replacing $H$ by $-H$ and exchanging the roles of $a$ and $b$. So the search may take the short side as the width.

| Width | Radius | States | Classes without a witness pair within the radius |
|---:|---:|---:|---:|
| 1 | 1 | 8 | 0 |
| 2 | 1 | 202 | 0 |
| 3 | 1 | 3,066 | 0 |
| 3 | 2 | 2,962 | 0 |
| 4 | 1 | 638,073 | some |
| 4 | 2 | 76,163 | 0 |
| 5 | 2 | 1,549,581 | 0 |

**Corollary 15.** Every box with a side of length three and another side of length at most five is connected by flips and trits.

**Proof.** The proof of Theorem 5 uses the push property only for the base of the box at hand, and its induction passes to the pieces of a cut. For a base with a side of length at most five these pieces are boxes with a side of length one or two, or boxes $D'\times\{0,1,2\}$ where $D'$ again has a side of length at most five. So it suffices that the push property holds for $H_0$ on every such base. A class without a cut has a nonplanar height by Lemma 3. It has a witness pair by Theorem 14, and so the push property for every planar target by Theorem 10. $\square$

[The cut paper](../notes/PC4168.md) already proves these boxes connected, along with the $3\times6\times N$ and $3\times7\times N$ boxes. Corollary 15 is a second proof by a different route, which uses only Lemma 1 of that paper. Each unit of width multiplies the number of states by about twenty, while a box not covered by the cut paper needs width eight.

**Classes with only central sites.** If every site of the clean tiling is central, its three floors are planar tilings and the middle one shares no domino with the other two. These classes contain cuts between floors, so they bear only on Conjecture 13. [central_all.py](../code/height3/central_all.py) tests every such class of a base for witness pairs at any distance. All 150,770 classes of the $5\times6$ base, all 1,019,184 of the $4\times8$ base and all 8,951,508 of the $6\times6$ base have witness pairs.

**Random cut-free classes.** Tilings were sampled by a Markov chain of flips and trits with weight $\lambda^{c}$, where $c$ is the number of central sites. Most uniform samples of small boxes have a cut between floors. Larger boxes and larger $\lambda$ make cut-free classes common.

| Base | $\lambda$ | Samples | Cut-free classes | With a middle-floor witness |
|---|---|---:|---:|---:|
| $8\times8$ | 1, 8, 16 | 900 | 23 | 23 |
| $10\times10$ | 8 | 200 | 5 | 5 |
| $12\times12$ | 1, 3, 16 | 450 | 90 | 90 |
| $16\times16$ | 2 | 300 | 245 | 245 |
| $20\times20$ | 0.5, 1, 2, 3 | 450 | 375 | 375 |
| $24\times24$ | 1 | 60 | 51 | 51 |
| $30\times30$ | 2 | 40 | 40 | 40 |

The 700 samples on the $8\times8$, $12\times12$ and $16\times16$ bases also counted bad sides. Every nonplanar sample had fewer bad sides than middle-floor dominoes.

**Adversarial search.** Simulated annealing over tilings of the $6\times6$, $6\times8$, $8\times8$ and $10\times10$ bases, 3,000,000 proposed moves per run, either minimized the number of middle-floor witnesses or maximized the number of bad sides minus the number of middle-floor dominoes. It found 291 distinct clean tilings without a middle-floor witness, all in classes with a cut. The difference never exceeded zero, and every class where it reached zero had a cut. On the $6\times6$ base such classes include some with a middle-floor witness. Four further runs of 2,000,000 moves on the $6\times6$, $4\times8$ and $6\times8$ bases minimized the number of witness steep edges of either kind and never reached a tiling without one.

### A counterexample to Conjecture 13

**Proposition 16.** On every rectangle of even area with both sides at least ten there is a cut-free height class with a nonplanar height and no witness pair.

**Proof.** Start with the following $10\times10$ example. The first three columns give the floors of a clean tiling $T$, the fourth a planar target $P$. Rows run from $y=9$ to $y=0$. The letters `n` and `s` point along increasing and decreasing $y$, `>` and `<` along increasing and decreasing $x$, and `^` and `v` along increasing and decreasing floor number.

```
><><s^s><s  ^^^^^v^^^^  vvvvvsvvvv  ><><s><><s
s><snsn^sn  ^^^^><sv^^  vvvvsn><vv  s><sns><sn
n^^nsns^ns  ^vv><snv^^  vs><n><svv  nssnsn><ns
><><nsn><n  ^><^sn^s^^  vnsv><vnvv  snnsn><><n
^><><n><><  vs><n><ns^  ><ns><s><v  n><n><><><
><><s><><^  ^ns><s><nv  v><n><ns><  ><><><s><s
s><sns><><  ^^n^sn^><^  vvsv><vnsv  s><><snssn
ns^nsns^^s  ^^vsn><vv^  vvn><s><nv  ns><snsnns
sn^snsn><n  ^^vn><^^^^  vv><snvvvv  sn><nsn><n
n><n^n><><  ^^^^v^^^^^  vvvvnvvvvv  n><><n><><
```

The middle domino from $(4,1)$ to $(5,1)$ has $m=-1$. Every internal grid line crosses an edge with $m\ne0$. For the two possible cuts between floors, the sets in Proposition 9 have isolated sites, the U-site $(3,3)$ and the W-site $(4,0)$. Thus the class is cut-free.

Write $G$ for the height of $P$. The difference $H_T-G$ is $4$ at 14 corners, $-4$ at 14 corners and zero at the other 93. In each of the 28 squares where it differs, no site ends a single-edge strand and no two adjacent sites are both U or both W. The clean tiling admits no flip or trit changing the height there. Proposition 8 therefore rules out both pushes at every discrepancy. This refutes the push property for $G$, so Theorem 10 rules out every witness pair. [counterexample.py](../code/height3/counterexample.py) checks the data and also tests all pairs directly. It finds 38 lowerable and 37 raisable interior corners. There are 28 pushes toward the horizontal straight target and 29 toward the vertical one, counting corners.

For the extension, take the final width even, exchanging axes if necessary. Add columns to the right up to that width, then rows at the top up to the required length. In the added region use the same planar dominoes in $P$ and on floor zero of $T$, with vertical dominoes above them. In the new columns pair consecutive rows starting at zero. In the new rows pair consecutive columns starting at zero.

To remove the new cuts, make the following planar flips in both $P$ and floor zero.

* Across the successive new column boundaries, starting between columns 9 and 10, flip two north-south dominoes to two east-west dominoes. Use rows $6,7$ and $8,9$ alternately, starting with $6,7$.
* Across the successive new row boundaries, starting between rows 9 and 10, flip two east-west dominoes to two north-south dominoes. Use columns $0,1$ and $2,3$ alternately, starting with $0,1$.

The first flip of each kind uses a common domino visible in the table. The squares are disjoint. The old grid lines still cross nonzero edges and the two isolated sites remain isolated. The flips change the two heights equally. All affected sites in the original square end single-edge strands before and after the changes, so none belongs to any of the 28 blocked squares. The difference is zero outside the original square. This proves the extension. $\square$

[counterexample_ext.py](../code/height3/counterexample_ext.py) builds this extension and checks it on the $10\times10$, $10\times11$, $12\times10$, $12\times11$ and $14\times13$ bases, computing pushes both with [localpush.py](../code/height3/localpush.py) and by Proposition 8. In each case the class is cut-free, the discrepancy stays in the original square, and there is no push toward $G$ and no witness pair.

### The straight target in every rectangle

**Theorem 17 (computer-assisted).** Let $L$ be even and let $H_0$ be the height of the planar tiling pairing consecutive columns starting at zero. In every height class with $H\ne H_0$ there is a push toward $H_0$.

**Corollary 18.** Every even-volume box with a side of length three is connected by flips and trits.

**Proof of the corollary.** Take an even side as the width. Each application of Theorem 17 reduces $\sum_p |H(p)-H_0(p)|$ by four. When the sum reaches zero, Lemma 3 gives the same tiling in every case, with the straight planar tiling on floor zero and vertical dominoes above it. $\square$

**Proof of Theorem 17.** Take a clean representative with single-edge strands on floor zero. Suppose $H\ne H_0$ and no push toward $H_0$ is possible. Put $\psi=(H-H_0)/4$. Extend to the whole plane by using the straight planar tiling on floor zero outside the box and vertical dominoes above it. This works since $L$ is even. Extend $\psi$ by zero. The difference equations still hold across the boundary, since neither matching crosses it. Every corner with nonzero discrepancy is interior to the old box. Its square and the single-edge strands meeting it are unchanged. By Proposition 8 the extension creates no push there.

Choose the first corner $p$ in order of increasing $j$, then increasing $i$, among those maximizing $|\psi|$. Take a window of $14\times14$ sites with coordinates $0,\ldots,13$ in each direction. Translate the configuration so $p$ lies at one of
$$
(6,6),\quad (6,7),\quad (7,6),\quad (7,7).
$$
Choose the horizontal translation even, so the straight target stays the same. Choose the vertical translation even if $\psi(p)>0$ and odd otherwise. An odd vertical translation reverses the colors, so it negates both the discrepancy and every push sign. Thus in window coordinates $\psi(p)>0$ and there is still no push toward zero.

Keep just the $13\times13$ interior corners. Put $K=\psi(p)$. At every such $q$ require
$$
-K\le\psi(q)\le K,\qquad \psi(q)<K\quad\text{if }q\text{ precedes }p.
$$
Every step changes $\psi$ by at most two, and every retained corner is within 14 steps of $p$. If $K>29$, subtract $K-29$ throughout the window. The new values lie between 1 and 29. This preserves the step equations, signs and required inequalities. So it suffices to use integers from $-29$ to $29$.

**Moves used in the window.** A cell on the rim can be matched outward. Keep only dominoes wholly inside the window. Mark U-sites and W-sites by their vertical dominoes. Mark a site V if it is W or is an end of a floor-zero edge inside the window with two U-ends. All V-sites can be made W simultaneously by slides. Call an edge available on a floor if it is present there or can be obtained by one of the following merges.

* Two U-ends give availability on floors one and two.
* Two V-ends give availability on floors zero and one.

At a square use the following sufficient conditions.

1. Flip on an outer floor if two opposite edges are available there. For floor zero, any needed merges use V-ends. A present floor-zero domino required on the other side stays in place because the slides for the merge touch neither end of that domino. For floor two the merges use U-ends and need no slides.
2. Flip on floor one if one edge is present there and its opposite available there, or if all four sites are U or all four are V. In the latter cases merge along the two opposite edges to be flipped. In the former case the present edge has central ends, untouched by the slides and merge.
3. Use a trit if adjacent edges are present on an outer floor and the middle floor, and the fourth site can supply the vertical domino on those floors. Require V for floors zero and one, U for floors one and two. The outer edge touches a central site, so it cannot slide. Any slide needed at the fourth site leaves both edges in place.

These tests can miss moves. Each move they report is possible in the class. If the outer domino being turned is east-west, the push sign is $s=(-1)^{i+j}$ at $(i,j)$. If it is north-south the sign is $-s$. A middle-floor flip has the opposite sign for the same initial direction. This follows by taking the change in $m$ on one side of the square.

**Finite check.** [straight_window.py](../code/height3/straight_window.py) builds a Boolean formula for each position of $p$. There is a variable for each possible domino inside the window. Require at most one per cell and at least one off the rim. Forbid a horizontal domino repeated on consecutive floors and a floor-two edge joining two W-sites. The V and availability marks use only implications from their defining conditions. Taking exactly the stated marks satisfies these implications.

Use a bit $B(q,k)$ for $\psi(q)\ge k$, for $-28\le k\le29$. Require monotonicity in $k$, $B(p,1)$, and the bounds above. For $k>0$, $\psi(q)\le-k$ implies $\psi(p)\ge k$, while $\psi(q)\ge k$ implies $\psi(p)\ge k$ or, for an earlier corner, $\psi(p)\ge k+1$.

For each east or north step from $(i,j)$ crossing $e$, the increment of $\psi$ is respectively
$$
-s\,m(e),\qquad -s\big((i\bmod 2)-m(e)\big).
$$
For each possible pattern of dominoes on $e$, impose this increment $\delta$ from $a$ to $b$ by the implications $\psi(a)\ge k\Rightarrow\psi(b)\ge k+\delta$ and their counterparts with $a,b$ exchanged and $\delta$ negated. Thresholds at or below $-29$ are true and those above 29 false. Finally each sufficient condition for a push of sign $d$ implies $d\psi(q)\ge0$, since a push toward zero was assumed impossible.

Thus a failure of Theorem 17 gives a satisfying assignment in at least one of four cases. Each formula is contradictory. The table gives the number of clauses added to derive the empty clause.

| $p$ | Variables | Initial clauses | Derived clauses |
|---|---:|---:|---:|
| $(6,6)$ | 12,574 | 215,927 | 248 |
| $(6,7)$ | 12,574 | 215,927 | 551 |
| $(7,6)$ | 12,574 | 215,927 | 125 |
| $(7,7)$ | 12,574 | 215,927 | 2,196 |

The proof files contain signed integers. Each line gives a clause, a zero, then indices of earlier clauses, numbered from one starting with the initial formula. Assume every literal of the new clause false. In the indicated order, each cited clause with a single remaining literal forces that literal true. A cited clause with no remaining literal gives a contradiction. Thus the new clause follows. The checker requires a contradiction for every line and the empty clause at the end. This proves Theorem 17. $\square$

The search used OR-Tools CP-SAT 9.15.6755. The proofs retain only the needed deductions and can be checked with the Python standard library. An earlier test with only a positive maximum, dropping the lower bound $-K$ on $\psi$, admitted a window at $(6,7)$. Such a partial matching need not extend to a box. Choosing an absolute maximum supplies the missing bound.

As a separate test, [straight_check.py](../code/height3/straight_check.py) checks the step equations and compares the move conditions with Proposition 8 at all 8,406 corners of the 1,401 classes on $4\times3$ and all 307,008 corners of the 34,112 classes on $4\times4$. Every predicted push is valid. The tests omit 208 and 13,852 push directions respectively, but still find a push toward the straight target whenever the discrepancy is nonzero.

[straight_embed.py](../code/height3/straight_embed.py) tests the formula of straight_window.py itself on real classes. It places each class in the window as in the proof, with the extension to the plane and the first maximum of $|\psi|$. It sets every variable from the tiling and evaluates every clause. On every class of the $4\times3$ and $4\times4$ bases other than the straight one, on every 200th class of the $4\times5$ base and on every 10,000th class of the $6\times4$ and $4\times6$ bases, every clause other than the push clauses holds. Every move the formula asserts at a corner of the box is a push of that sign by Proposition 8, 679,394 moves in all. So the formula is consistent apart from the absence of pushes, and its move conditions are sound on these classes.

### Reproduction

Run these commands from `code/height3`.

* Run `python straight_window.py` to verify Theorem 17 using [straight66.txt.gz](../code/height3/straight66.txt.gz), [straight67.txt.gz](../code/height3/straight67.txt.gz), [straight76.txt.gz](../code/height3/straight76.txt.gz) and [straight77.txt.gz](../code/height3/straight77.txt.gz) alongside the script. Run `python straight_check.py 4 3` and `python straight_check.py 4 4` for the small-base comparison. Run `python counterexample.py` to verify Proposition 16 on the original base. Use Python with assertions enabled. `python straight_embed.py 4 4 1` runs the embedding test of the formula, and `python counterexample_ext.py 12 11` checks the extension of Proposition 16. [central_extremal.py](../code/height3/central_extremal.py) gives the all-central data of Section 8 (`python central_extremal.py 4 6`).

* [height3.rs](../code/height3/height3.rs) is a standalone Rust program. Compile it with `rustc -O height3.rs -o height3.exe`. It enumerates the tilings of $L\times M\times3$, computes $H$, and has two modes. `height3 L M` tests every strict local extremum of every tiling and prints the counts quoted under "A fixed corner is not enough". `height3 L M fibre` partitions the tilings into height classes and tests the push property for every planar target, giving the first table. On one core the $4\times4$ base takes about 25 minutes in the first mode and 12 minutes in the second.
* `python window_size.py n` solves the window formula for an $n\times n$ window (needs PySAT).
* [detour.py](../code/height3/detour.py) and [random_test.py](../code/height3/random_test.py) run the window searches. `python random_test.py L M samples seed 2` prints the radius counts.
* [frozen.py](../code/height3/frozen.py) runs the frozen-window count.
* [classenum.py](../code/height3/classenum.py) lists the height classes by Proposition 7 (`python classenum.py L M`). [classlocal.py](../code/height3/classlocal.py) checks Proposition 8 against a search over all height-preserving moves (`python classlocal.py 3 4`), and [sidecrit.py](../code/height3/sidecrit.py) and [sidecrit2.py](../code/height3/sidecrit2.py) check Propositions 11 and 11′ against Proposition 8 (`python sidecrit2.py 4 4 all`).
* [fastLL.py](../code/height3/fastLL.py) tests the steep edges of every class with Propositions 11 and 11′. [witpairs.py](../code/height3/witpairs.py) searches the classes without a witness steep edge for witness pairs and gives the last columns of the class table. `python witpairs.py 4 5` takes a few minutes, the $3\times8$ and $4\times6$ bases a few hours. [nowit_cuts.py](../code/height3/nowit_cuts.py) lists the cuts of the classes without a middle-floor witness. [nowit_full.py](../code/height3/nowit_full.py) tests every steep edge of those classes with Proposition 8 and compares the result with Proposition 11′. It also prints the cut-free classes without a witness steep edge. The 36 of the $4\times6$ base are in [classes46.txt](../code/height3/classes46.txt). [check38.py](../code/height3/check38.py) repeats the tests by a search over all tilings of each class (`python check38.py 3 8`, or `python check38.py 4 6 classes46.txt`). [pushprop.py](../code/height3/pushprop.py) tests the push property for every planar target, and [chains.py](../code/height3/chains.py) looks for chains of steep edges, in listed classes. [maxex.py](../code/height3/maxex.py) tests the choice of a pair maximizing $H(a)-H(b)-d(b,a)$. [badcount.py](../code/height3/badcount.py) counts bad sides.
* [localpush.py](../code/height3/localpush.py) decides the pushes at a corner from the four sites of its square, and [localcheck.py](../code/height3/localcheck.py) compares it with Proposition 8 (`python localcheck.py 4 5 0.1`). [strip.py](../code/height3/strip.py) runs the search of Theorem 14. `python strip.py L r reach` searches all lengths, and `python strip.py L r count M` counts the kept classes of each length up to $M$, keeping every class when `r` is `none`. [central.py](../code/height3/central.py) computes heights and pushes of classes with only central sites, and [central_all.py](../code/height3/central_all.py) tests every such class of a base (`python central_all.py 4 8`). [closest.py](../code/height3/closest.py) tests the extremal corners for closest targets and [onesided.py](../code/height3/onesided.py) the one-sided push property (`python closest.py 4 4`, `python onesided.py 4 4 cutfree`).
* [weighted_random.py](../code/height3/weighted_random.py) runs the weighted samples (`python weighted_random.py L M samples seed lambda`). It uses [steep_random.py](../code/height3/steep_random.py) for $m$ and the cut test. [anneal.py](../code/height3/anneal.py) runs the adversarial search (`python anneal.py L M steps seed beta wit` or `... bad`).

## 8. What remains

Theorem 17 settles the straight-target case of Theorem 5. Proposition 16 shows why requiring a push toward every planar target is too strong, even for classes without cuts. The obstruction at a prescribed corner in Section 7 is compatible with Theorem 17. The proof uses the global maximum of the absolute discrepancy and allows a push elsewhere in its window.

It remains to find a proof of the straight-target result without the finite calculation. Smaller windows may make this feasible. [window_size.py](../code/height3/window_size.py) rebuilds the formula for an $n\times n$ window and solves it with CaDiCaL through PySAT, without certificates. For $n=12$ all four cases are contradictory. For $n=6$ the cases $(6,6)$ and $(7,6)$ already are, $(6,7)$ needs $n=10$ and $(7,7)$ needs $n=12$. The all-central case of the witness-pair question also remains open. The counterexample uses noncentral sites. When all sites are central, the question concerns three planar tilings whose middle one shares no domino with the other two.

There a natural extremal argument fails. Let $\psi=H-G$ for a planar target $G$. Because the middle tiling shares no domino with the outer ones, the corner maximizing $\psi$ and then $h_0+h_2$ is a strict local maximum of $h_0+h_2$. It cannot be lowered exactly when its hot sides lie one in $T_0\setminus T_2$ and one in $T_2\setminus T_0$ and $T_1$ contains at most one cold side. Requiring that this corner can be lowered or its counterpart at the minimum raised holds for every class and target on the $3\times4$, $4\times4$ and $4\times5$ bases. It fails for 1,250 of the 4,080,682 pairs on $4\times6$ and for 3,744 of 9,046,200 sampled pairs on $5\times6$ ([central_extremal.py](../code/height3/central_extremal.py)). So a proof of the all-central case cannot rest on these two corners alone.

For boxes with all three sides greater than three the general connectivity question remains open here.
