# Every box of even volume is connected by flips and trits

2026-12-26. Hand proof, complete in this note. No outside review. The theorem is also [proved in Lean 4](../code/lean/README.md), where a local rule replaces Lemmas 2 and 3. The proof was found and checked with the help of an AI assistant (Anthropic's Claude). The programs in `code/flow/` test the lemmas and run the proof as an algorithm; the proof does not depend on them.

> **Theorem.** Let B be a box with even volume. Any two domino tilings of B are joined by flips and trits.

This answers Question 4.3 of [Klivans and Saldanha (2025)](https://arxiv.org/abs/2507.22625) in the affirmative. Equivalently, moves along alternating cycles of length 4 and 6 connect all dimer configurations of the box.

**Idea.** In two neighbouring floors the dominoes define a flow on the grid vertices, and the flow is conserved. Black vertical dominoes and black holes are sources, white ones are sinks, and only the four box corners add a single unit each. If a flow line runs from a black vertical to a white vertical, flips and trits along it remove both. After cutting off loops, we can rule out conflicts by counting the arc ends that extend into the interior of a simple closed curve. If no line joins two verticals, all flow of the verticals ends in holes or corners. This bounds the number of verticals by the number of holes, up to the corners, and two neighbouring pairs of floors cannot both profit from the corners.

A box with a side of length 1 is planar, and flips are enough there (Thurston). So let all sides be at least 2, and take a base a×b with **ab even** and N floors.

## 1. Setting

*Sites* are the unit faces of the rectangle [0,a]×[0,b], coloured black and white like a chessboard. *Vertices* are the grid points. A vertex inside the rectangle has four faces around it, alternately black and white. A vertex on a side has two, one of each colour. A **box corner** has one. As ab is even, two of the four corner sites are black and two are white.

A **slab** is two neighbouring floors over a×b. Some cells are *holes*: they belong to dominoes that leave the slab. M is the set of sites with a vertical domino inside the slab, and M_b, M_w are the numbers of black and white sites in M. H_b, H_w are the numbers of black and white hole cells, both floors together. The *class* of a slab is everything reached by flips and trits inside it; the holes stay fixed. The **excess** is

  e = 2|M| − (number of hole cells) = 2M_b + 2M_w − H_b − H_w.

In each floor the horizontal dominoes cover as many black as white sites, and the rectangle has as many black as white sites. Adding both floors, 2M_b + H_b = 2M_w + H_w. Hence

  **e = 4M_w − 2H_b = 4M_b − 2H_w**,  and e is even.  (1)

For a site t and one of its vertices v let **d_v(t)** be the number of horizontal dominoes at t, in both floors, that point to v's side. The *block* of v is the set of faces around v. So d_v(t) counts the dominoes of t that lie in the block of v.

## 2. The flow

Give the pair (v,t) the value

  1 − d_v(t) if t is black,  −(1 − d_v(t)) if t is white.

Value +1 means that a line **enters** v out of the face t. Value −1 means that a line **leaves** v into the face t. This gives the following inside one black face t. For a white face reverse all arrows: an arc there runs from d = 0 to d = 2, and half arcs run into the centre.

| Site t | d at its four vertices | Lines in the face |
|---|---|---|
| horizontal in both floors, partners in perpendicular directions | 2, 1, 1, 0 | one arc, from the vertex with d = 2 to the opposite vertex |
| horizontal in both floors, same partner (a *stack*) | 2, 2, 0, 0 | two parallel arcs, away from the partner |
| horizontal in both floors, partners in opposite directions | 1, 1, 1, 1 | none |
| vertical, or hole in both floors | 0, 0, 0, 0 | four half arcs, from the centre of t to its vertices |
| hole in exactly one floor | 1, 1, 0, 0 | two half arcs, to the vertices with d = 0 |

The sites of the last two rows are the **charges**. *Each charge has 4 or 2 half arcs, an even number.* Black charges send lines out, white charges take lines in.

**Lemma 1 (conservation).** At every vertex except the box corners, as many lines enter as leave. At a black box corner exactly one line enters and none leaves. At a white box corner exactly one leaves and none enters.

*Proof.* Every horizontal domino in the block of v has one black and one white end, and both are faces at v. So Σ d_v(t) is the same over the black and over the white faces at v. Away from the box corners there are as many black as white faces at v, so the values add up to 0. At a box corner the only face has d = 0. ∎

Each face has at most one end at v. So there are at most four ends at v, in the cyclic order of the faces, and at most two lines pass through v. Join entering to leaving ends at each vertex by a **non-crossing pairing**. One exists: take two neighbouring ends of opposite kind, then the other two. Draw every arc inside its own face. This gives **lines**. A line is closed, or it starts at a black charge or a white box corner and ends at a white charge or a black box corner. Lines do not cross each other or themselves. Two passages may touch at a vertex.

**Lemma 2 (parity).** Let Γ be a simple closed curve made of full arcs and at most one interior grid edge, passing through no box corner. At each grid vertex on Γ, count the ends of arcs and half arcs that extend from that vertex into the strict interior of Γ. Ignore arrow directions and omit the arcs of Γ itself. **The total count is even.**

*Proof.* Form a graph from the arcs and half arcs whose open interiors lie inside Γ, taking the charge centres as vertices too. The interior of each arc or half arc that is not part of Γ lies entirely on one side of Γ, since it meets neither a grid edge nor another arc. Thus each grid vertex strictly inside Γ has its full degree, which is even by Lemma 1. No box corner is inside. Since Γ avoids the interior of every charge face, each enclosed charge has degree two or four. The degrees at the vertices on Γ sum to the count in the statement. This sum is even because the sum of all degrees is twice the number of edges. ∎

Whenever Γ follows a paired passage at a vertex, that vertex contributes zero or two. Indeed, the non-crossing pairing puts both ends of any remaining pair on the same side of Γ. This holds even if that pair belongs to another visit of the same line.

The [review of the original proof](EVERYBOX_REVIEW.md) gives a counterexample to the earlier crossing formulation of Lemma 2.

## 3. A line can be chosen without conflict

**Lemma 3.** Suppose that for some non-crossing pairing a line runs from S to T. Then for some non-crossing pairing a line L from S to T has these properties.

* (a) L meets every vertex at most once.
* (b) L uses every site at most once.
* (c) If two arc sites of L are joined by a domino, they are consecutive on L, the white one first, and at the vertex v between them both have d_v = 2.

*Proof of (a).* Let v be the first vertex that L meets a second time. The four ends at v all belong to L, with in₁, out₁ on the first visit and in₂, out₂ on the second. The part Γ of L from out₁ to in₂ is a simple closed curve through v. At every other vertex Γ follows a paired passage, so the contribution there is even. As the pairs {in₁,out₁} and {in₂,out₂} do not cross, there are two cyclic orders up to reflection.

* *in₁ out₁ out₂ in₂.* The ends out₁ and in₂ of Γ separate in₁ from out₂. Exactly one of these two remaining ends extends into the interior of Γ, so v contributes one, contradicting Lemma 2.
* *in₁ out₁ in₂ out₂.* The pairs {in₁,out₂}, {in₂,out₁} do not cross either. With them the line from S to T is shorter, and the loop is a closed line.

Repeat. The number of arcs of the line drops each time.

*Proof of (b), (c).* Let L have property (a). Let b and w be sites joined by a domino, b black on the left, w white on the right. Let g be the grid edge between them, with ends p (below) and q (above). At p and at q both d(b) and d(w) are at least 1. So:

* every arc of b starts at p or q, at a vertex with d = 2;
* every arc of w ends at p or q, at a vertex with d = 2.

If an arc of w and an arc of b on L use the *same* vertex, then by (a) they are the entering and the leaving end of one visit: L comes through w and goes on through b. That is (c).

Now suppose that two arcs of L lie in b or w (both in b, both in w, or one in each) and one uses p, the other q. A site used twice is a stack, so a failure of (b) is of this kind too. By reflection let L visit p before q. Let Γ be the part of L from p to q together with g. By (a) it is a simple closed curve. No arc runs along g or across it, since g lies between the faces b and w, and neither has an arc along g. Call the side of g towards b left and the side towards w right.

* *At p,* Γ uses g and the outgoing end of L. If L leaves into b, the sector between g and that end on the left is empty, so all remaining ends are on the right. Otherwise L enters from w, immediately to the right of g. Replacing this incoming end by g moves across no other end, so any spare pair stays on one side by non-crossing.
* *At q,* Γ uses g and the incoming end of L. If L enters from w, the sector between g and that end on the right is empty, so all remaining ends are on the left. Otherwise L leaves into b, immediately to the left of g. Replacing this outgoing end by g again leaves any spare pair on one side.

Thus the incoming end at p lies on the right and the outgoing end at q on the left. The interior of Γ is on the same side all along the open edge g, so exactly one of these two ends contributes. Any spare pair at p or q contributes zero or two, and Γ follows a paired passage at every other vertex. The total is odd, contradicting Lemma 2. ∎

## 4. A line can be carried out

**Lemma 4.** Let L be a line with the properties (a), (b), (c) of Lemma 3.

1. If L runs from a black vertical x to a white vertical y, the class has a slab with verticals M − {x,y}.
2. If L runs from a black vertical x to the box corner of a black corner site c, the class has a slab with verticals M − x + c. If x = c, nothing has to be done.
3. If L runs from the box corner of a white corner site c to a white vertical y, the class has a slab with verticals M − y + c.

*Proof.* Let t and t′ be consecutive faces on L, with the vertex v between them: L enters v out of t and leaves into t′. By the definition of the ends, d_v(t) = 0 if t is black and 2 if t is white, and d_v(t′) = 2 if t′ is black and 0 if t′ is white. There are four cases, each a move in the block of v:

| t, t′ | Move |
|---|---|
| black, black | *Step.* t and t′ are the two black faces at v, and both dominoes of t′ lie in the block. A vertical on t moves to t′. If the partners of t′ are two different white faces, this is one trit. If t′ forms a stack with one white face u, flip the stack to two verticals, then flip the verticals on t and u to a stack. |
| white, white | *Step, backwards.* In the same way a vertical on t′ moves to t. |
| white, black | *Birth.* Both dominoes of t and both of t′ lie in the block. In a floor where t and t′ are not joined, each is joined to the other face of the opposite colour. These two dominoes are parallel, and a flip joins t to t′. After that t and t′ form a stack, and a flip turns it into verticals on t and t′. |
| black, white | *Meeting.* t and t′ are neighbours. If both carry verticals, a flip removes both. |

So each arc site of L gets a vertical once, by a step or a birth, and loses it once, by a step or a meeting. The exception is the corner site c in cases 2 and 3, which keeps it. Do first all births, then the steps, each run in its own direction, then the meetings. A move that puts a vertical on a site s destroys only the dominoes of s (in a birth, those of both sites). No other site of L needs them. For by (c) an arc site of L joined to s by a domino is next to s on L, with both dominoes of both sites in the block between them; that is a birth, where both sites get their verticals together. By (b) no site is entered twice. So every move finds its dominoes in place. The verticals x and y are used only at the ends of L. ∎

## 5. The count

For one non-crossing pairing let κ_w be the number of white box corners whose line ends at a white vertical, and κ_b the number of black box corners whose line starts at a black vertical. Let η_w, η_b be the numbers of white and black corner sites that are holes in at least one floor.

**Lemma 5.** If no line joins a black vertical to a white vertical, then e ≤ κ_w − η_b and e ≤ κ_b − η_w.

*Proof.* 4M_w lines end at white verticals. They start at black holes or white box corners. The black holes send out 2H_b lines, two for each hole cell. For every black corner site that is a hole, one of these lines ends at once at its box corner. So 4M_w ≤ 2H_b − η_b + κ_w, and (1) gives the first bound. Exchange the colours for the second. ∎

A corner site that is a hole takes the line of its own box corner. So κ_w ≤ 2 − η_w and κ_b ≤ 2 − η_b.

**Proposition 6.** Let |M| be least in the class of the slab. Then:

* **F1.** e ≤ 2.
* **F2.** If e = 2, no corner site is a hole. Some slab of the class with the same |M| has a vertical on a black corner site, and some slab of the class with the same |M| has one on a white corner site.
* **F3.** If e ≥ 0 and a black corner site is a hole, some slab of the class with the same |M| has a vertical on a white corner site. The same holds with the colours exchanged.

*Proof.* By Lemmas 3 and 4 (1) no line joins a black to a white vertical, so Lemma 5 applies. F1 is clear. If e = 2, then κ_w = κ_b = 2 and η_w = η_b = 0; use Lemma 4 (2) and (3). If e ≥ 0 and η_b ≥ 1, then κ_w ≥ 1; use Lemma 4 (3). ∎

## 6. Proof of the theorem

Number the floors 1, …, N. Let U_z be the set of verticals between floors z and z+1, u_z = |U_z|, and u_0 = u_N = 0. Among all tilings reachable from the given one take one with the least sum Σ u_z. The slab z, floors z and z+1, has M = U_z, and its holes are U_{z−1} and U_{z+1}. So |U_z| is least in its class, and

  e_z = 2u_z − u_{z−1} − u_{z+1}.

**Claim.** e_z + e_{z+1} ≤ 0 for 1 ≤ z ≤ N−2.

*Proof.* All e are even and at most 2. So if the claim fails, one of the two is 2 and the other is at least 0. Say e_z = 2 and e_{z+1} ≥ 0; the other case is the mirror image. By F2 move inside slab z until U_z contains a black corner site. No u changes, so the tiling still has the least sum, and |U_{z+1}| is still least in its class, which may be a new one. That site is now a hole of slab z+1. By F3 move inside slab z+1 until U_{z+1} contains a white corner site. Again no u changes, and U_z stays as it is. That site is now a hole of slab z, and still e_z = 2. This contradicts F2. ∎

**All u_z are 0.** Put D_z = u_z − u_{z−1} for 1 ≤ z ≤ N. The claim says D_z ≤ D_{z+2}. The sum of all D_z is 0.

* *N odd.* 0 ≤ u_1 = D_1 ≤ D_3 ≤ … ≤ D_N = −u_{N−1} ≤ 0, so D_z = 0 for all odd z. For even z we have D_2 = u_2 ≥ 0 and D_2 ≤ D_4 ≤ …, so all are at least 0. Their sum is 0, so all are 0.
* *N even.* The sums D_{2j−1} + D_{2j} increase with j. The first is u_2 ≥ 0 and the last is −u_{N−2} ≤ 0. So all are 0, and u_z = 0 for even z. Then for odd z the slab z has no holes, and e_z = 2u_z ≤ 2. Without holes M_b = M_w by (1), so u_z is even. Hence u_z = 0.

So every tiling is joined to one in which every floor is a tiling of the a×b rectangle. Any two tilings of a rectangle are joined by flips (W. P. Thurston, *Conway's tiling groups*, 1990). So any two tilings of the box are joined. ∎

**Number of moves.** The proof is an algorithm. Two verticals disappear after at most three lines, and carrying out a line takes O(ab) moves. So any two tilings are joined by O((ab)²N) moves. The flips inside the floors at the end need no more than that.

## 7. Where the assumptions are used

| Assumption | Used in | Without it |
|---|---|---|
| trits | the step in Lemma 4 | Over all slabs and pairings, 8 lines on 2×2 and 144 on 2×3 cannot be carried out. On 2×3 also F2 and F3 fail. |
| ab even | (1), and two corner sites of each colour | On 3×3 Lemmas 1 and 4 hold in the full check, but Lemma 5, F2 and F3 fail. |
| the base is a rectangle | four box corners; floors connected by flips | A missing cell is a hole of every slab. Lemmas 1 to 5 stay true, but its charge appears in every slab, and the sum in §6 gives nothing. |

## 8. Computer checks

**Full check on small bases** ([flow_check.js](../code/flow/flow_check.js)). The program lists all slabs with any holes, finds the true classes by union-find over all flips and trits, and goes through *every* non-crossing pairing. For every line it tests that the class has a member with exactly the verticals stated in Lemma 4. It also tests Lemma 1, Lemma 5 for every pairing, and F1 to F3 for all least members.

| Base | Slabs | Classes | Pairings | Lines | Failures |
|---|---:|---:|---:|---:|---:|
| 2×2 | 108 | 66 | 128 | 356 | 0 |
| 2×3 | 1,511 | 742 | 2,208 | 8,188 | 0 |
| 2×4 | 21,497 | 8,278 | 39,116 | 179,268 | 0 |
| 2×5 | 305,184 | 92,370 | 691,336 | 3,780,972 | 0 |
| 3×4 | 5,493,583 | 1,320,554 | 21,453,676 | 139,267,300 | 0 |

**The proof as an algorithm.** Two programs take a tiling of a whole box to one without verticals. They check every flip and trit on the cells and assert Lemmas 1, 3 and 5 on the way. No assertion failed.

* [flow.py](../code/flow/flow.py): 1,678 random tilings of eight boxes from 2×3×3 to 8×8×8, 14×13×4 and 20×20×3, and the two tilings of [LOOPS](LOOPS.md) with a frozen four-floor window (7×7×8 and 8×8×8), in every direction with an even base.
* [flow_second.js](../code/flow/flow_second.js), a second implementation: three stored tilings with many verticals, and 530 random tilings of 6×7×7, 3×10×4 and 5×6×5. Its code is separate, but the first part of `flow.py` was read before it was written.

| Stored tiling | Verticals | Longest line | Flips | Trits |
|---|---:|---:|---:|---:|
| 26×26×28 | 5,040 | 113 | 15,236 | 5,205 |
| 50×50×56 | 40,642 | 407 | 211,985 | 68,286 |
| 98×98×112 | 291,118 | 1,061 | 3,025,107 | 1,184,780 |

**Single lines** ([flow_lines.py](../code/flow/flow_lines.py)). On 5,303 random slabs over 3×10, 6×7 and 12×11, 220,656 lines between verticals and box corners were carried out one by one, and the verticals compared with Lemma 4. No failure.

The logs are in `code/flow/out/`. Run the programs from `code/flow/`:

~~~text
node flow_check.js 2 5                                  about a minute
node flow_check.js 3 4 trits 0/3                        one of three parts, several minutes, 2.5 GB
python flow.py 5 6 7 60 11                              seconds
python flow.py frozen                                   seconds
python flow_lines.py 6 7 25 1                           25 seconds
node flow_second.js file tilings/50x50x56.txt.gz xyz    about 15 seconds
~~~
