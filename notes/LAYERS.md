# Peeling a box in diagonal layers

## Results

This note treats boxes of every size at once. Nothing here proves connectivity of a new family. It reduces the general question to a statement about a single diagonal layer.

> **Update, 2026-12-18. The Layer Claim is false.** Its Exchange Claim fails for a two-cell path in a free layer, at t = 15 (744 cells, [TWOSTRIPS.md](TWOSTRIPS.md)) and at t = 24 ([PATHS.md](PATHS.md)). A weaker sufficient hypothesis that allows one exterior domino to move, called G, is false as well, at t = 22 in the $24\times24\times24$ box ([SIDE.md](SIDE.md)). So peeling a box in layers by this induction cannot prove connectivity. **Connectivity of general boxes remains open.** The two saved tilings at t = 15 and t = 24 are joined by flips and trits in every complete even-volume box containing the region, so the counterexamples say nothing against the theorem. Sections below are kept as written on 2026-12-16. The follow-up notes are [STAIRS.md](STAIRS.md) (peeling from one corner), [PATHS.md](PATHS.md), [TWOSTRIPS.md](TWOSTRIPS.md), [ROWS.md](ROWS.md), [COUNTING.md](COUNTING.md) and [SIDE.md](SIDE.md). All of these are unreviewed by anyone outside.

* [Theorem 1](#2-the-reduction) shows that connectivity of every even-volume box follows from the **Layer Claim**: the ways to match a set of cells of one diagonal layer into the next layer are connected by single flips and trits. The claim was open when this note was written and is now **refuted** (see the update above).
* [Section 3](#3-why-single-cells-are-not-enough) gives a region in the $8\times8\times8$ box showing that the same induction with one cell at a time fails.
* [Proposition 2](#4-two-parts-of-the-layer-claim) splits the Layer Claim into an Exchange Claim, which concerns matchings in one layer, and an Escape Claim. [Proposition 3](#4-two-parts-of-the-layer-claim) lists the three shapes of a shortest counterexample to the Exchange Claim.
* [Lemmas 4 to 6](#5-when-a-flip-is-blocked) describe when a flip is blocked and settle some of these cases.

The proofs are by hand and have not been reviewed independently. [Section 6](#6-computations) lists the computations. They are exact matching computations without certificates, and none of them is used in a proof.

## 1. Layers

Let $B$ be a box and $x^{*}$ the corner with the largest coordinates. Describe a cell $x$ by $u=x^{*}-x$, so $u$ has nonnegative entries, and put $|u|=u_1+u_2+u_3$. **Layer** $l$ is the set of cells with $|u|=l$. Every domino joins two consecutive layers, $u$ in layer $l$ and $u-e_m$ in layer $l-1$. Layer $0$ is the corner $x^{*}$. The opposite corner $o$ is the only cell of the last layer.

For a set $C$ of cells of layer $t$ let $R(t,C)$ consist of all layers below $t$ together with $C$.

A **state** of $(t,C)$ is an injective map $M$ from $C$ to layer $t-1$ such that $M(u)=u-e_m$ for some $m$ depending on $u$, and such that $R(t-1,C')$ has a tiling, where $C'$ is the part of layer $t-1$ outside $M(C)$. Two states are joined by a **link** if a flip or a trit leads from some tiling of $R(t,C)$ that contains the dominoes $\{u,M(u)\}$ to a tiling that contains the dominoes $\{u,M'(u)\}$.

A link has one of three forms. A flip changes $M$ at one cell. A trit with one cell in layer $t$ changes $M$ at one cell. A trit with three cells in layer $t$ turns three cells $q-e_1,q-e_2,q-e_3$ of $C$, and it uses only their partners. Whether $u$ can be turned from $u-e_i$ to $u-e_j$ by a link of the first two forms depends only on $u,i,j$ and on the set of cells of layer $t-1$ outside $M(C\setminus\{u\})$.

> **Layer Claim.** For all $t$ and $C$, the states of $(t,C)$ are connected by links.

## 2. The reduction

**Theorem 1.** For a box $B$, the Layer Claim holds if and only if for all $t$ and $C$ the tilings of $R(t,C)$ are connected by flips and trits. In particular the Layer Claim implies that the tilings of $B$ are connected.

**Proof.** In $R(t,C)$ the cells of $C$ have neighbors only in layer $t-1$. So a tiling of $R(t,C)$ consists of a state $M$ and a tiling of $R(t-1,C')$.

Assume the Layer Claim and use induction on $t$. For $t=0$ the region has at most one cell and there is nothing to show. For $t\ge1$ two tilings with the same state are connected by the induction hypothesis for $R(t-1,C')$. A link joins some tiling with state $M$ to some tiling with state $M'$. Since the states are connected by links, all tilings are connected.

Conversely, take two states and a tiling for each. A path of flips and trits between the tilings changes the state only by links. Finally $B=R(t,\{o\})$ for the last layer $t$. $\square$

## 3. Why single cells are not enough

A simpler induction would remove the cells of a layer one at a time, each with its partner, and join the possible partners of the next cell while all earlier dominoes stay fixed. This fails.

Let $B$ be the $8\times8\times8$ box and $c=(1,4,1)$ in the coordinates $u$ above, in layer $6$. Let $R$ consist of $c$, all layers up to $4$, and the following ten cells of layer $5$:
$$
(0,0,5),(0,1,4),(0,2,3),(0,3,2),(0,4,1),(1,3,1),(2,3,0),(3,2,0),(4,1,0),(5,0,0).
$$
$R$ has 46 cells. The other 466 cells of $B$ have a tiling in which every domino has a cell in layer $6$ or in a later layer. So $R$ is what is left when the cells are removed in the order of their layers, starting at $o$, with $c$ last in layer $6$. The cell $c$ has the two possible partners $(0,4,1)$ and $(1,3,1)$. The component of a tiling with the first partner has 122 tilings, all with the first partner. The component of a tiling with the second has 108, all with the second. `counterexample.py` checks these statements by listing the components.

This region does not contradict the Layer Claim, because there the earlier cells of layer $6$ can move. We collected 75 regions in which a cell has two partners that no single move joins while the earlier cells are fixed. In all of them a few moves of earlier cells open the way. For these regions we did not check that each occurs inside a box.

## 4. Two parts of the Layer Claim

Call two states of $(t,C)$ **adjacent** if they differ at exactly one cell of $C$, or if they differ by turning three cells $q-e_1,q-e_2,q-e_3$. No flip or trit is required to exist.

> **Exchange Claim.** For all $t$ and $C$, the states of $(t,C)$ are connected by adjacency.

> **Escape Claim.** Any two states that differ at exactly one cell are connected by links.

**Proposition 2.** The Layer Claim is equivalent to the Exchange Claim and the Escape Claim together.

**Proof.** States joined by a link are adjacent, so the Layer Claim implies both. Conversely, a turn of three cells is a link, and the Escape Claim replaces every other adjacency by links. $\square$

The Exchange Claim is a question about one layer. The sets $C'$ in layer $t-1$ for which $R(t-1,C')$ has a tiling are the bases of a matroid: they are the sets that complete the cells of layers $t-3,t-5,\ldots$ to a perfect matching with layers $t-2,t-4,\ldots$, so they are the bases of a contraction of a transversal matroid.

**Proposition 3.** Suppose the Exchange Claim fails for $(t,C)$. Let $M_1,M_2$ be states that are not connected by adjacency and differ at as few cells as possible. Then one of the following holds.

1. They differ by one closed cycle with at least four cells of $C$.
2. They differ by one path $l_0,c_1,l_1,\ldots,c_n,l_n$ with $n\ge2$, $M_1(c_i)=l_{i-1}$ and $M_2(c_i)=l_i$. Let $H_0$ be the set of cells of layer $t-1$ outside $M_1(C)\cup\{l_n\}$. For $0<i<n$ the region $R(t-1,H_0\cup\{l_i\})$ has no tiling.
3. They differ by at least two paths, and switching a proper nonempty subset of these paths never gives a state.

**Proof.** The dominoes of $M_1$ and $M_2$ at the cells where the two states differ form disjoint cycles and paths. Every cell of $C$ on them has degree two, so the paths end in layer $t-1$. If switching a proper part of this set in $M_1$ gives a state $M'$, then $M'$ differs from $M_1$ and from $M_2$ at fewer cells. By minimality it is connected to both, a contradiction. Switching a cycle does not change the image of $M_1$, so it always gives a state. Hence a cycle is the whole difference, and it has at least four cells of $C$, since a cycle with three is a turn. This is case 1. If there are only paths and at least two of them, we are in case 3. If there is one path, then $n\ge2$. Switching only $c_{i+1},\ldots,c_n$ gives an injective map whose unused cells are $H_0\cup\{l_i\}$. It is not a state, which is case 2. $\square$

## 5. When a flip is blocked

This section concerns the Escape Claim. Use box coordinates again, so $c+e_m$ is one layer closer to the corner $x^{*}$. Let $R$ be a region that consists of a set of cells of layer $t$ containing $c$, a set of cells of layer $t-1$, and all layers below $t-1$. Let $\{i,j,k\}=\{1,2,3\}$ and
$$
d=c+e_i,\quad g=c+e_j,\quad f=c+e_k,\quad p=d+e_j,\quad b=d+e_k,\quad h=g+e_k,\quad r=p+e_k .
$$
Let $D_m$ be the distance from $c$ to the far wall in direction $m$, so $D_m=u_m(c)$. Let $c_m$ be the distance from $c$ to the near wall. Write $(\alpha,\beta,\gamma)$ for the cell $c+\alpha e_i+\beta e_j+\gamma e_k$, and call $\alpha+\beta+\gamma$ its *height*. Cells of odd height are black, the others white.

Assume that $R$ has a tiling $T_1$ with $\{c,d\}$, that $g$ is a cell of $R$ and that $p$ is in the box. The pair $(d,g)$ is **blocked** if no tiling of $R$ contains both $\{c,d\}$ and $\{g,p\}$, so that no flip turns $c$ from $d$ to $g$.

**Lemma 4.** Let $(d,g)$ be blocked. Let $Y=R\setminus\{c,d\}$, and let $Z$ be the smallest set of black cells that contains $T_1(p)$ and contains $T_1(w)$ for every white $w\in Y$ next to a cell of $Z$. Then $g\notin Z$, $Z$ meets the far walls $i$ and $j$, and one of the following holds.

1. $Z$ misses the far wall $k$. Then $Z=X$, where $X$ is the set of cells of height $1$ with $\alpha,\beta\ge1$, every tiling of $R$ contains the dominoes $\{x,x+e_k\}$ for $x\in X$, $c_k\ge D_i+D_j-1$, and no cell of $R$ in layer $t$ is next to $X$.
2. $Z$ meets all three far walls.

**Proof.** If $g\in Z$, there are $x_0=T_1(p)$, $w_1$, $x_1=T_1(w_1),\ldots,x_n=g$ with $w_s$ next to $x_{s-1}$. Replace the dominoes $\{p,x_0\},\{w_1,x_1\},\ldots,\{w_n,x_n\}$ by $\{g,p\},\{x_0,w_1\},\ldots,\{x_{n-1},w_n\}$. The result contains $\{c,d\}$ and $\{g,p\}$, a contradiction.

Let $N(Z)$ be the set of white cells of $Y$ next to $Z$. It contains $p$, and $T_1$ matches it with $Z$, so $|N(Z)|=|Z|$. Suppose $Z$ misses the far wall $m$. Then $x\mapsto x+e_m$ maps $Z$ into $N(Z)$, because these cells have height at least $2$ and belong to $R$. The sizes agree, so $N(Z)=Z+e_m$ and $p-e_m\in Z$. For $m=i$ this cell is $g$ and for $m=j$ it is $d\notin Y$. Both are impossible. So $Z$ meets the far walls $i$ and $j$.

Suppose $Z$ misses the far wall $k$. Then $N(Z)=Z+e_k$ has no cell of layer $t$, and $p-e_k\in Z$. If $x\in Z$ and $x+e_i$ is in the box, then $x+e_i\in N(Z)$ and $x+e_i-e_k\in Z$. The same holds for $j$. Starting at $p-e_k$ this gives $X\subseteq Z$. Its last cell $(D_i,D_j,1-D_i-D_j)$ is in the box, so $c_k\ge D_i+D_j-1$. The white cells of $R$ next to $X$ are those of $X+e_k$, because $x+e_i=(x+e_i-e_k)+e_k$. So $T_1$ matches $X$ with $X+e_k\ni p$, the set $X$ has the closure property, and $Z=X$. In every tiling of $R$ the cells of $X$ are matched into $X+e_k$, which has the same size. The sum of the $k$-coordinates grows by $|X|$, and by at most one for each cell. So each $x$ is matched with $x+e_k$. $\square$

**Lemma 5.** In case 1 of Lemma 4 with $D_k=0$, the region $R$ has no tiling with $\{c,g\}$.

**Proof.** Case 1 is symmetric in $i$ and $j$, so we show that tilings $T_1$ with $\{c,d\}$ and $T_2$ with $\{c,g\}$ cannot both exist, and may assume $D_j\le D_i$. Here $\gamma\le0$ for all cells. Let $J$ be the set of cells of $R$ with $\alpha\le0$, except $c$. Heights are nonnegative, so $\beta\ge1$ on $J$. For a tiling $T$ let $n(T)$ be the number of dominoes with a white cell $(0,\beta,\gamma)$ and a black cell $(1,\beta,\gamma)$, minus the number with a black cell $(0,\beta,\gamma)$ and a white cell $(1,\beta,\gamma)$. Put $q=\lfloor D_j^2/4\rfloor$.

*Balance.* A cell of $J$ has neighbors outside $J$ only at $\alpha=1$, except that $g$ is also next to $c$. So the number of black cells minus the number of white cells in $J$ is $[\{c,g\}\in T]-n(T)$. Hence $n(T_2)=n(T_1)+1$.

*Upper bound.* A white cell $(0,\beta,\gamma)$ of height $0$ in $J$ would be next to $(1,\beta,\gamma)\in X$, which Lemma 4 excludes. The white cells with $\alpha=0$, $\beta\ge1$, $\gamma\le0$ and height at least $2$ number $\sum_{\beta=1}^{D_j}\lfloor\beta/2\rfloor=q$. So $n(T)\le q$.

*Lower bound.* Let $S$ be the set of black cells with $\alpha,\beta\ge1$, height $l\ge3$ and $2\beta\ge l+1$. Let $Q$ be the set of white cells with $\alpha,\beta\ge1$, height $l\ge4$ and $2\beta\ge l$. A neighbor of $S$ with $\alpha\ge1$ lies in $Q$ or has height $2$ and lies in $X+e_k$, which is matched with $X$. So $T$ matches each cell of $S$ with a cell of $Q$ or with a white cell at $\alpha=0$. A white cell $(1,\beta,\gamma)$ next to a black cell $(0,\beta,\gamma)$ also lies in $Q$ or in $X+e_k$, since $\gamma\le0$ and $\beta\ge1$. Let $n_+$ and $n_-$ be the two numbers whose difference is $n(T)$. Then $n_-$ cells of $Q$ are matched with cells at $\alpha=0$, so at most $|Q|-n_-$ cells of $S$ are matched into $Q$, and the others are counted in $n_+$. Hence $|S|\le|Q|-n_-+n_+$, that is $n(T)\ge|S|-|Q|$.

*Count.* Fix $\beta$ and compare height $l$ in $S$, for odd $l$ with $3\le l\le2\beta-1$, with height $l+1$ in $Q$. These rows have $D_i-\max(1,l-\beta)+1$ and $D_i-\max(1,l+1-\beta)+1$ cells. This uses $\beta\le D_j\le D_i$ and $c_k\ge D_i+D_j-1$. The difference is $1$ for $l\ge\beta+1$ and $0$ otherwise. There are $\lfloor\beta/2\rfloor$ odd $l$ with $\beta+1\le l\le2\beta-1$. So $|S|-|Q|=q$.

Thus $n(T)=q$ for every tiling $T$ of $R$, which contradicts $n(T_2)=n(T_1)+1$. $\square$

**Lemma 6.** In case 1 of Lemma 4 let $D_i=D_j=1$ and $D_k\le3$, and let $c+e_i-e_j$ and $c+e_j-e_i$ not belong to $R$. If $R$ also has a tiling with $\{c,g\}$, then $R$ has a tiling that contains $\{c,d\},\{g,h\}$ and one of $\{b,r\},\{b,f\}$. So some tiling of $R$ allows a trit, or two flips in a row, that turn $c$ from $d$ to $g$.

**Proof.** Now $\alpha,\beta\le1$ for all cells, and $X=\{p-e_k\}$, so $p$ is matched with $p-e_k$ in every tiling. Lemma 5 gives $D_k\ge1$. Let $T_2$ be a tiling with $\{c,g\}$. The neighbors of $g$ are $c,p,h,c+e_j-e_i$ and $c+e_j-e_k$. The last one is next to $X$, so it is not in $R$. Hence $T_1$ contains $\{g,h\}$, and in the same way $T_2$ contains $\{d,b\}$.

Let $G=R\setminus\{c,d,g,p-e_k,p,b,h\}$, $y_1=T_1(b)$ and $y_2=T_2(h)$. Let $P$ be the set of black cells $y$ for which $G\setminus\{y\}$ has a tiling, and $N$ the set of white cells of $G$ next to $P$. Then $y_1,y_2\in P$. If $T$ is a tiling of $G\setminus\{y\}$ with $y\in P$, then

$$T(w)\in P\ \text{ for every } w\in N, \tag{*}$$

because alternating paths that start at $y$ reach exactly $P$.

Suppose the lemma is false. Then $r,f\notin P$. In $G$ the only possible neighbor of $r$ is $(1,1,2)$. So $D_k\ge2$, and $T_1$ and $T_2$ match $r$ with $(1,1,2)$. By $(*)$ we have $(1,1,2)\notin N$, so $(1,0,2),(0,1,2),(1,1,3)\notin P$. The neighbors of $b$ are $d,r,f,(1,0,2),(1,-1,1)$, so $y_1=(1,-1,1)$, and likewise $y_2=(-1,1,1)$. Hence $(1,-1,2),(-1,1,2)\in N$.

*$D_k=2$.* By $(*)$, $T_1$ matches $(1,0,2)$ and $(0,1,2)$ with white cells outside $N$. Both have only $(0,0,2)$ left, a contradiction.

*$D_k=3$.* The cells $(1,1,1),(1,0,2),(0,1,2),(1,1,3)$ are not in $P$. Outside $N$ they have only the neighbors $(1,1,2),(0,0,2),(1,0,3),(0,1,3)$. So $T_1$ matches these two sets with each other, and by $(*)$ the four white cells are not in $N$. Hence $(0,0,3),(1,-1,3),(-1,1,3)\notin P$. By $(*)$ the partner of $(1,-1,2)$ in $T_1$ is in $P$. It is not $(1,0,2)$, $(1,-1,3)$ or $y_1$. It is not $(0,-1,2)$, since then $(0,0,2)\in N$. So it is $(1,-2,2)$, and $(1,-2,3)\in N$. In the same way $T_2$ gives $(-2,1,3)\in N$. Now the three black cells $(0,0,3),(1,-1,3),(-1,1,3)$ have only $(-1,0,3)$ and $(0,-1,3)$ left, a contradiction. All cells named here are in the box, because $y_1$ and $y_2$ are. $\square$

## 6. Computations

Run the programs from `code/layers`. They use only the Python standard library. "No low walls" means that the box is so large that layers up to $t$ do not meet its near walls.

| Sets $C$ | Result for the Layer Claim | Command |
|---|---|---|
| All sets in layers $t=2,3,4,5$, no low walls | Connected for all 15, 207, 4,972 and 292,400 sets for which $R(t,C)$ has a tiling | `python layer_claim.py 5 all` |
| All sets in one layer: $2\times3\times3$ with $t=3$; $3\times3\times3$ and $3\times3\times4$ with $t=4$; $2\times4\times4$ with $t=4,5$; $3\times4\times4$ with $t=5$ | Connected | `python layer_claim.py 4 all 0 1 2,2,3` |
| Random sets, no low walls | Connected: 6,519 for $t=6$ and 134 for $t=7$ | `python layer_claim.py 6 random 400` |
| Sets that contain all neighbors of some missing cells | Connected: 6,919 for $t=6$ and 84 for $t=7$ | `python layer_claim.py 6 rings 400` |
| Sets driven toward few states | Connected: 41,696 checks for $t=6$ and 1,586 for $t=7$ | `python layer_claim.py 6 few 400` |
| 75 regions with $6\le t\le9$ where one cell has two partners that no link joins while the earlier cells are fixed | Joined by 3 to 7 links when the earlier cells may move, also when these are placed as unfavorably as possible | `python escape.py` |

`brute.py` compares the program with a complete list of tilings and with flips and trits found directly from the cells. It agreed on 205 random sets with $t\le4$. The searches with a time limit are random, so their counts vary between machines.

## 7. What is open

Both the Exchange Claim and the Escape Claim are open. For the Exchange Claim one needs to know which sets $C'$ of layer $l$ give a region $R(l,C')$ with a tiling. By the matroid description this holds if $C'$ has the right size and $|C'\cap F|\le r(F)$ for a suitable list of sets $F$ with rank $r(F)$.

An earlier version of this note asked whether, without low walls, it is enough to take the convex sets $F=\{u:v_m\le u_m\le a_m\text{ for }m=1,2,3\}$ of the layer and the unions of two such sets that overlap. **The answer is no.** The sets below are circuits of the matroid: they are dependent, and they become independent when any one cell is removed.

**Example A, layer 9.** Let $H$ consist of the three side rows $\{u:\min_m u_m=0\}$ without the corners $(9,0,0)$ and $(0,9,0)$. It has 25 cells, which is the rank, and it is a circuit whose closure is the three side rows. So $R(9,H)$ has no tiling. If $|H\cap F|>r(F)$, then $F$ contains $H$ and lies in its closure. No two convex sets inside the three side rows cover $H$, so none of the conditions in the question shows that $R(9,H)$ has no tiling.

**Example B, layer 11.** Let $F=\{u:u_1\le1\text{ or }u_2\le1\}\cap\{u:u_3\le8\}$. It has 36 cells, which is the rank, it is a circuit, and it is equal to its closure. So $R(11,F)$ has no tiling, and by the same argument the condition for $F$ itself is the only one that shows this. Every correct list of conditions contains $F$.

`two_sets.py` checks both examples by exact matching computations. The tests in `counting.py` found no exception for $l\le8$. For $l=3,4,5$ it tries every $C'$ of the right size, and convex sets alone are enough. For $l=6,7,8$ it tries random sets that fill one or two convex sets almost completely. In layers $l\le8$ the set of Example A has more cells than the rank, so these tests could not find it.

We do not know a description of all sets $F$ that are needed. The Escape Claim remains open in the two cases of Lemma 4.
