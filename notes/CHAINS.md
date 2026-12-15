# Counting spanning chains in domino tilings

Let $D$ be a rectangle of sites, and let the floors of the box be $0,\ldots,N-1$, where $N\ge3$. Choose any coordinate direction as vertical. Its length need not be even. Write $M_i$ for the horizontal matching on floor $i$ and $H_i=V(M_i)$ for its sites. A planar flip acts within a floor and a vertical flip acts in a plane containing the chosen direction.

We give a count preserved by every vertical flip. It detects when vertical flips can clear two end floors. A single count applies at every interface of the same tiling. Minimizing it over a component gives constraints on arbitrarily many dominoes at once.

* On any one floor the best change of the count by planar flips is an exact minimum cut problem, even with holes or frozen portions of the planar matching.
* After removing identical copies on consecutive floors, arbitrary planar flips on the first two floors together cannot increase the count. There is an exact criterion for strict decrease in terms of the edges that can occur on those two floors. The other end obeys the same rule.
* For heights three and four these end conditions decide strict decrease by planar flips on **all** floors with the vertical dominoes fixed.

## 1. An invariant of vertical flips

A spanning chain is a tuple $(e_0,\ldots,e_{N-1})$ with $e_i\in M_i$ such that consecutive edges have exactly one common site in projection. Consecutive copies of the same edge are forbidden. Let $K(T)$ count these tuples. In particular a pair of equal consecutive edges gives no transition, even though there are two shared sites.

**Theorem 1.** The entire set of spanning chains is invariant under vertical flips. The following are equivalent.

1. $K(T)=0$.
2. Vertical flips can clear the top two floors of horizontal dominoes.
3. Vertical flips can clear the bottom two floors of horizontal dominoes.

**Proof.** A vertical flip inserts or removes two copies of one edge $e$ on consecutive floors. A chain using either copy would have to use the other, since no other edge at that neighboring level touches $e$. This is forbidden. All tuples that use neither copy remain available.

For sufficiency reduce the horizontal trace by the slides and deletions of [the vertical-flip normal form](../notes/AXIS.md#1-a-normal-form-at-fixed-box-height). In its earliest placement a highest occupied floor $j$ has an overlapping chain of $j+1$ edges, one per floor starting at zero. Consecutive edges on such a chain cannot be equal since the trace is reduced. Thus $K=0$ implies $j<N-1$. Above an endpoint of a highest edge the remaining column is tiled vertically, so the number of empty horizontal floors at the top is even. There are at least two. An empty trace already suffices. Reflect for the other end. Necessity follows from invariance. $\square$

Consequently $K=0$ gives a cut, at height $N-2$ when clearing the top. In a smallest counterexample a component missing the straight tilings has positive $K$ in every direction by [volume induction](../notes/PC4168.md#1-a-reduction-allowing-all-three-axes). For a fixed direction one can minimize $K$ over this component without making any choice of interface. The minima for different directions may be attained by different tilings.

## 2. A cost on any one floor

For projected edges $e,f$ write $e\sim f$ when they share exactly one endpoint. For any grid edge $e$ on floor $i$, whether present or absent there, put
$$
L_0(e)=1,\qquad
L_i(e)=\sum_{f\in M_{i-1},\, f\sim e} L_{i-1}(f).
$$
Use the reverse recurrence
$$
R_{N-1}(e)=1,\qquad
R_i(e)=\sum_{f\in M_{i+1},\, f\sim e} R_{i+1}(f).
$$
Thus $L_i$ counts ways to arrive at a proposed edge from below and $R_i$ counts ways to continue above it. Each sum has at most two terms. The weights
$$
w_i(e)=L_i(e)R_i(e)
$$
are independent of $M_i$. For every replacement $P$ of this floor matching on the same sites,
$$
K(T[M_i\leftarrow P])=\sum_{e\in P} w_i(e).
$$
Indeed a chain has a unique edge on the chosen floor, and the two partial chains concatenate independently there. All counts have polynomial bit length since $K\le |M_0|2^{N-1}$.

To decide the best possible change we must restrict $P$ to the correct planar flip component.

### Which planar matchings are reachable?

Orient the edges of the **full** rectangle from black to white. Write $l(e),r(e)$ for the faces on the left and right of $e$, including a single exterior face. Fix $M=M_i$ and use the same notation for its edge indicators. Every perfect matching $P$ on $D[H_i]$ has a unique integer face function $p$, zero on the exterior, with
$$
P(e)=M(e)+p(l(e))-p(r(e)).
$$
This follows by summing signed interior indicators of the alternating cycles in the difference. Conversely enforce $0\le P(e)\le1$ on $D[H_i]$ and $P(e)=0$ elsewhere. These conditions on an integer $p$ give a matching since the added circulation leaves every incident count unchanged.

For bounds $a_e\le P(e)\le b_e$ use a directed constraint graph on faces. Give $r(e)\to l(e)$ length $b_e-M(e)$ and $l(e)\to r(e)$ length $M(e)-a_e$. Each arc $u\to v$ of length $d$ means $p(v)\le p(u)+d$. All lengths are zero or one. Form the strongly connected components of the zero-length arcs. Freeze to value zero the exterior and every face in a component containing more than one face.

**Lemma 2.** A matching $P$ is reachable by planar flips on this floor if and only if its face function vanishes at every frozen face.

**Proof.** A planar flip changes exactly one bounded face by one unit. Faces in the same zero-length component are forced equal by the constraints. Starting at zero, a component with two or more faces therefore cannot move.

Conversely suppose $p$ is feasible with the prescribed zeros. If its maximum is positive, consider the faces at that maximum. Decreasing one such face by one can be blocked only by a tight outgoing arc. That arc must have length zero and go to another maximum face. Ignore self-loops, which impose no restriction. The zero arcs on the positive maximum have no directed cycle, since a nontrivial such cycle would consist of frozen faces. Choose a sink and decrease it. If the minimum is negative choose a source among minimum faces and increase it. These changes preserve feasibility. Each changes the four boundary indicators of one square by alternating units, so all four sites are present and the change is a legal planar flip. The sum of absolute values decreases to zero. Reverse the sequence. $\square$

The frozen components matter even when the exterior value is specified. Feasibility alone allows a group of equal variables to change together, which a sequence of individual flips cannot necessarily do.

### Minimizing the cost

**Theorem 3.** At any floor a single minimum cut computes the least $K$ reachable by flips in that floor alone and yields a sequence attaining it. In particular, if this minimum is zero then such planar flips followed by vertical flips give an end cut.

**Proof.** Set $m$ equal to the number of bounded faces in the full rectangle. Since both directions of each adjacency have length at most one, a simple path from the exterior gives $-m\le p(f)\le m$. The expression for the objective is
$$
K(T)+\sum_f c_f p(f),\qquad
c_f=\sum_{l(e)=f}w_i(e)-\sum_{r(e)=f}w_i(e).
$$
Use Boolean variables $z_{f,k}$ meaning $p(f)\ge k$ for $-m<k\le m$. Values at thresholds $\le -m$ are true. Require the following implications and prescribed values.

* $z_{f,k}$ implies $z_{f,k-1}$.
* For each arc $u\to v$ of length $d$, $z_{v,k}$ implies $z_{u,k-d}$.
* On each frozen face prescribe the values for $p(f)=0$.

These are exactly the feasible functions in Lemma 2 because $p(f)=-m+\sum_k z_{f,k}$. Up to an additive constant we minimize the sum of $c_f$ over true variables, counting each true threshold once.

Make the source side of a cut the true set. Give each implication an arc of capacity greater than the sum of all absolute threshold costs. Prescribe true or false by such an arc from the source or to the sink, respectively. For a positive cost add an arc of that capacity from the variable to the sink. For a negative cost add an arc of its absolute value from the source to the variable. The all-zero face function gives a cut satisfying every prescription, so a minimum cut violates none. Its finite cost equals the objective up to a constant. Decode the minimizing matching and use Lemma 2. $\square$

One can also test whether a given edge occurs in any reachable matching. Require $P(e)=1$ in the difference constraints, retaining the **original** frozen faces. The resulting integral system is feasible exactly when there is no negative cycle, by shortest paths after identifying the frozen faces and normalizing their value to zero. This test does not attach a cost to the edge.

## 3. Two consecutive floors at the end

First clean the tiling by repeatedly deleting any aligned copies of an edge on consecutive floors by a vertical flip. The number of horizontal dominoes decreases, so this stops, and Theorem 1 preserves $K$. We only require that there are no aligned copies left on neighboring floors.

Fix floors two and above for now. Write $P=M_0$, $Q=M_1$. Let $\mathcal E_i$ be the union of the edges in all matchings reachable from $M_i$ by planar flips within floor $i$. These sets can be computed by Lemma 2 and the edge test above. Define
$$
W=\bigcup_{\substack{f\in M_2\\R_2(f)>0}} V(f).
$$
These are the sites on floor two from which a chain can reach the other end. When $N=3$ every horizontal edge on floor two contributes.

**Theorem 4.** From the cleaned tiling, arbitrary planar flips in floors zero and one, with no flips elsewhere, give a final count at most the original $K$. Strict decrease is possible if and only if at least one of the following holds.

1. Some edge in $\mathcal E_0\cap\mathcal E_1$ meets $W$.
2. Some $f\in M_2$ with $R_2(f)>0$ belongs to $\mathcal E_1$.

**Proof.** Every site in $H_1$ is also in $H_0$, since floor zero can only point upwards or be horizontal. For $u\in H_1\cap H_2$ let $f_u$ be its floor-two edge and $q_u$ its edge in the newly chosen floor-one matching $Q'$. Let $P'$ be the new floor-zero matching. Count chains according to the unique site through which they pass from floor one to floor two. This gives
$$
K'=2\sum_{u\in H_1\cap H_2}R_2(f_u)
\,\mathbf 1_{\{q_u\ne f_u\}}
\,\mathbf 1_{\{q_u\notin P'\}}.
$$
For $q_u\ne f_u$ the site of this transition is unique. At the bottom the two endpoints of $q_u$ offer two distinct incoming edges unless the bottom matching contains $q_u$ itself, in which case neither transition is allowed. This proves the formula, including the factor two.

The original indicators are all one by cleanup. All weights are nonnegative and independent of $P',Q'$. Hence the only way to improve is to zero an indicator at a positive-weight site. The two conditions are precisely these possibilities. In the first case the two matchings realizing the common edge can be reached independently, since they are on different floors. In the second case only the floor-one matching need change. $\square$

The common edge test allows both floors to change before the two copies are canceled. Along any such sequence the count never exceeds its initial value, even if it rises after an intermediate decrease.

**Corollary 5.** At a positive component minimum, clean the tiling as above. On the first two floors the sets of attainable planar edges must be disjoint at every edge meeting $W$. Every floor-two edge continuing to the far end must be excluded from the attainable set on floor one. Both statements hold simultaneously at the opposite end with the indices reversed.

There is a useful choice of placement for the bottom test. Reduce the trace and put it in its latest placement. Every horizontal event now begins a chain reaching the top, by the recurrence for the longest successor chain. Thus $W=H_2$. Also every $q\in M_1$ meets $W$. In particular, every such $q$ must be impossible in the planar flip component of the bottom floor. This conclusion is simultaneous over all edges of $M_1$ and uses no separation assumption.

### The two shortest nontrivial heights

**Corollary 6.** At heights three and four, starting after cleanup, a strict decrease of $K$ by planar flips with all vertical dominoes fixed is possible if and only if $\mathcal E_i\cap\mathcal E_{i+1}$ has an edge for some neighboring floors with the following additional condition in height four. The edge must meet $H_1\cap H_2$.

**Proof.** In height three the count for arbitrary new floor matchings is
$$
4\,|M_1\setminus(M_0\cup M_2)|.
$$
Indeed a middle domino has two possible predecessors and two possible successors unless an aligned copy on either side blocks it.

In height four count by the unique site $u\in H_1\cap H_2$ of the central transition. Each site contributes four unless its two central edges agree or one of those edges has a copy on the neighboring outside floor, in which cases it contributes zero. Initially every site contributes four. An attainable common edge between the two central floors thus suffices. For a common edge on floors zero and one, the affected sites are exactly its endpoints in $H_2$. The opposite end has the symmetric restriction. All required pairs of matchings can be reached independently by Lemma 2. $\square$

## 4. A trit after arbitrary planar preparation at one end

For a site $t$ put $\rho(t)=R_2(f_t)$ when $t\in H_2$ and $\rho(t)=0$ otherwise. In a square with cyclic order $u,v,y,x$ suppose the original bottom pair has a vertical at $y$ and
$$
ux\in\mathcal E_0,\qquad uv\in\mathcal E_1.
$$
Planar flips on the first two floors can prepare these edges simultaneously. They and the vertical at $y$ admit a trit. It gives bottom $xy$, floor-one $vy$ and a vertical at $u$.

**Proposition 7.** Suppose neither test of Theorem 4 gives a decrease. The change from the cleaned starting tiling to the result of this preparation and trit is
$$
K'-K=
\begin{cases}
-2(\rho(u)+\rho(v)), & vy\in M_2,\\
2(\rho(y)-\rho(u)), & vy\notin M_2.
\end{cases}
$$

**Proof.** All preparations preserve $K$ by Theorem 4. In its formula every positive term survives the preparation. The floor-one sites change by replacing $u$ with $y$. The old bottom edge $ux$ could not equal any other floor-one edge since $u$ was paired with $v$. The new bottom edge $xy$ cannot equal any other floor-one edge since $y$ is now paired with $v$. Thus away from $u,v,y$ all terms are unchanged. The new floor-one edge contributes $2(\rho(v)+\rho(y))$ unless it equals its floor-two copy, when it contributes zero. Subtract the old contribution. $\square$

Together Theorem 4 and Proposition 7 decide strict decrease by arbitrary planar preparation on the end pair followed by at most one trit there. For a minimum with no immediate drop the inequalities on $\rho$ must hold for **every** preparable square. For example, if $\rho(u)>0$, an admissible new site $y$ must have at least that much weight. No search through the individual planar tilings is required.

## 5. A restriction on all attainable end paths

A different choice of minimum gives a condition on individual dominoes. Write $m=|M_1|$. Minimize $m$ in a component for the chosen end. We impose no minimality condition on $K$ here. When $m=0$ the chain count is zero. In the other direction Theorem 1 clears both bottom floors when $K=0$.

**Lemma 8.** At such a minimum every edge of $M_1$ occurs in a spanning chain.

**Proof.** Reduce the trace and take its latest placement. Its surviving occurrences can only move upward from their original levels, since each original level is bounded above by the length of a longest successor chain subtracted from $N$. Their floor parity is unchanged by the slides and deletions. In particular no new occurrence can move to floor one from below. Each event finally on floor one was already there. Minimality of $m$ forces every original floor-one edge to survive there.

By latest placement each such event has a successor chain reaching the top. As the reduced trace contains no consecutive copies, this chain has the required single-site overlaps. Its two bottom neighbors are distinct since an aligned copy would permit a reduction. Hence it extends down to floor zero. Theorem 1 transfers these spanning chains back to the original tiling. $\square$

Fix the vertical dominoes between floors one and two. Their sites form $B$. This separates the remaining cells into a bottom pair and a rear region, with the incident sites removed on the appropriate faces. Let $\mathcal Q$ consist of the edges attainable on floor one by any sequence within the bottom pair that ends with $m$ horizontal edges on floor one. Allow flips and trits, including changes of the crossings between floors zero and one. Independently take any reachable tiling of the rear region, keeping the same $B$.

**Theorem 9.** In every such rear tiling the following hold simultaneously for all $e\in\mathcal Q$.

* $e\notin M_2$.
* At least one endpoint of $e$ belongs to $W$.

Equivalently, the endpoints of the live floor-two edges form a vertex cover of the graph of attainable floor-one edges, while the floor-two matching itself avoids every edge of this graph. In particular, writing $J$ for the live floor-two matching, $2|J|\ge \nu(\mathcal Q)$, where $\nu$ is maximum matching size.

**Proof.** The two sequences can be performed independently because their active cells are disjoint. The final tiling still has the minimum $m$. An edge copied on floor two could be canceled to lower $m$. An edge having no endpoint in $W$ has no chain to the top, contradicting Lemma 8. Each edge of a matching in $\mathcal Q$ requires a different site of the cover. $\square$

The endpoint condition uses only existence of a chain and permits different rear supports for different rear tilings. There is no requirement to realize all edges of $\mathcal Q$ together.

## 6. Scope

The chain count separates the choices of direction and interface. It gives a common objective across the full height, with exact tests for one planar layer, for a pair at an end, and for that pair with one trit after planar preparation. Lemma 8 and Theorem 9 impose a separate necessary condition at a minimum of the number of floor-one edges. None guarantees a strict decrease from every positive minimum. In particular a sequence changing the crossings behind the end pair can change the weights used in the tests.
