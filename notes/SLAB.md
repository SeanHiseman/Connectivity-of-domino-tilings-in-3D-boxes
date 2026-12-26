# Two crossings: the Slab Lemma and the window lemma

2026-12-22. Hand proof, no outside review. The programs in `code/slab/` test the steps of the argument. No enumeration is a premise.

This note proves, on **every rectangular base**, the first case of the window lemma LLW of [EXCESS §1](EXCESS.md#1-the-reduction): windows with two middle crossings. LLW for every number of crossings would prove that every even-volume box is connected. It remains open from four crossings on.

**Slab Lemma (SL).** On any rectangular base, take two floors with two missing inner cells at a black site $m_1$ and a white site $m_2$, and two missing exterior cells at a black site $h$ and a white site $h'$. From every tiling, flips and trits within the slab reach a tiling admitting the one-slab alternating search path from $m_1$ to $m_2$. Either or both same-colour pairs may coincide.

**Window theorem.** On every rectangular base, a four-floor window with $D=2$ and positive excess reaches $D=0$. In fact the two slabs can be prepared separately with fixed crossings, followed by alternating cancellation. A **slab** is a pair of floors, a **crossing** is a vertical domino between floors 1 and 2, and $D$ is the number of crossings.

The key quantity is the least number of steps, on a route between the crossings, that go against the search rule. Travel along the projected dominoes of both floors is free. A trit at a well-chosen place lowers this number.

## 1. The search and its distance

Colour sites by the parity of the coordinate sum, even black. A **jewel** is a vertical domino in the slab. A **bond** is a base edge carrying a horizontal domino on at least one of the two floors. The **original search** starts at $m_1$, goes from black to any neighbouring white, and goes from white to black only on an inner domino or between two jewels. It succeeds on reaching $m_2$. There is no inner domino or jewel at an inner omission.

Suppose the original search fails, and let $X$ be its reached set. Every neighbour of a black site in $X$ lies in $X$. Every domino leaving $X$ must therefore leave at a white site, and it must be exterior since an inner one would be followed. Write $l$ for their number. Count exterior black and inner white cells positively, the others negatively, over $X$. A full column contributes zero and each internal domino contributes zero. Counting first the omissions and then the dominoes gives

$$
1-\mathbf 1_{h\in X}+\mathbf 1_{h'\in X}=-l.
$$

The $1$ is the missing inner black cell. The computation counts both omissions at a through site. Thus $h\in X$, $h'\notin X$ and $l=0$. With no exterior holes the equation would be $1=-l$, so in that case the original search always succeeds.

Give each directed grid step cost zero except for a white-to-black step with **neither a bond nor two jewels**, which costs one. A walk can visit any site, even one with both cells missing. Write $d(p)$ for least cost from $m_1$ to $p$, $g(p)$ for least cost from $p$ to $m_2$ and
$$
K=d(m_2).
$$
The reverse search computes $g$ by starting at $m_2$ and exchanging the colours. The potential to increase is $-K$.

* $K=0$ exactly when the original search succeeds. Indeed success gives a zero-cost path. On failure no bond leaves $X$ and no two jewels straddle its boundary, so even the enlarged zero-cost search has reached set exactly $X$. Only the original search is used to perform cancellation.
* If $K>0$, then $d(h)=0$ and $g(h')=0$. For the second assertion apply the same count backwards.
* Removing a double (the two copies of a base edge) by a flip replaces it with two jewels. Every free step remains free, so $K$ cannot rise. Remove all doubles. Now any nonjewel other than an omission has exactly two distinct bonded neighbours, one per floor.

Call a step $w\to q$ **tight** if it costs one and occurs on a cheapest walk. Here $w$ is white and $q$ black. Equivalently,
$$
d(w)+1+g(q)=K
$$
for a cost-one step. Put $i=d(w)$. Then $d(q)=i+1$, $g(w)=g(q)+1$, by optimality of subwalks. Neither endpoint is a defect. The black omissions have $d=0$, and the white ones have $g=0$. A bond costs zero in both directions and therefore preserves both labels. A tight step exists whenever $K>0$. In particular one can choose the first paid step, with $i=0$.

## 2. A tight step leads to a jewel

Work after double removal. Write $q=w+e$. If both sites of a tight step are nonjewels, each has a bond perpendicular to $e$, since their common edge carries no domino and there is only one other parallel direction. They cannot both have bonds in the same perpendicular direction $v$. Otherwise
$$
 w \longrightarrow w+v \longrightarrow q+v \longrightarrow q
$$
would be free, using two bonds and a black-to-white step. Thus for one choice of unit normal $v$ the bonds at $w$ point along $-e,v$ and those at $q$ along $e,-v$.

Put $r=w+v$ and $a=q+v$. The rectangle supplies $a$. The steps $w\to r\to a$ are free, so $a\to q$ must cost one and is tight with the same $i$. If $a$ is a jewel, stop. Otherwise $q$ is bonded to $q+e$, and we can replace $a\to q$ by
$$
a\to a+e\to q+e\to q.
$$
The last two steps are free. The rectangle supplies $a+e$, so $a\to a+e$ is tight, still with the same $i$.

This translates the original step by $e+v$. At $a$ the directions $-v$ and $e$ are excluded by the two tight steps just found. Thus if both new endpoints are nonjewels the bonds at $a$ point along $-e,v$, forcing the same normal $v$ next time. Repetition would leave the finite rectangle. Thus we find a tight step with a jewel endpoint, without changing the tiling or the cost level. In a one-site-wide rectangle the initial two nonjewels are already impossible.

## 3. One push strictly decreases $K$

Only one endpoint of a tight step can be a jewel. First suppose it is $w$. The case of a jewel at $q$ follows by reversing the entire walk and exchanging the colours and ends. In the reversed problem the black omissions again have distance zero from the start, and the white ones have distance zero to the end.

Choose any bond from $q$ perpendicular to $e$, say to $a=q+v$. It exists because $q$ has two bonds and none to $w$. Put $r=w+v$, present by rectangularity.

~~~text
    p     r     a
                |
    b     w*    q

          c
~~~

Here $e$ points right and $v$ up. The star marks the jewel at $w$. The sites $p,b,c$ are needed only in the second case. The bond $qa$ gives $d(a)=i+1$. Since $w\to r$ costs at most one and $r\to a$ is free,
$$
i+1=d(a)\le d(r)\le d(w)+1=i+1.
$$
Thus $r$ cannot be a black defect, and if it were a jewel then $w\to r$ would be free, contradicting $d(r)=i+1$.

**Direct push.** If $r$ is bonded to $a$, the bend $r,a,q$ has jewel $w$ opposite it. A trit replaces the bend by $r,w,q$, leaving a jewel at $a$. Now $w\to q$ is free.

**Indirect push.** Otherwise $r$ cannot bond to $a$ or $w$. Its two bonds must go to $r+v$ and $p=r-e$. In particular $b=w-e$ exists by the rectangle. Since $p$ is bonded to $r$ and $b\to p$ is free, $d(b)\ge i+1$. The edge from $w$ gives equality. Thus $b$ too is neither a jewel nor a defect.

A cheapest walk through the tight step enters $w$ from a black neighbour of distance $i$. This cannot be $q,r$ or $b$, so $c=w-v$ exists and has that distance. The rectangle supplies $b-v$ from $b$ and $c$. This white neighbour of $c$ has distance at most $i$. Thus $b$ has no bond to $b-v$, and none to $w$. Its two bonds must include $bp$. The bend $r,p,b$ has jewel $w$ opposite it. Push to $r,w,b$, leaving a jewel at $p$. Now $w\to r\to a\to q$ is free. The last bond $aq$ is unchanged.

In either case the two bend dominoes use different floors. Replace each by the edge on its own floor from its other endpoint to $w$, and move the jewel to the old bend centre. These are the alternate matchings of the six cells of a cube with opposite corners omitted. No double is created.

**Why the rest of the walk still works.** Take a cheapest walk containing this step, deleting zero-cost loops to make it simple. Let $z$ denote the old bend centre ($a$ or $p$). Its distance was $i+1$, so the prefix to $w$ avoids $z$. The prefix ends on entering $w$ by a free black-to-white step. None of its costs increases. The new route from $w$ to $q$ saves one. The suffix from $q$ avoids $w$. The only old free steps it might lose are departures from the white site $z$ along one of the two old bonds. If the suffix uses such a departure $z\to l$, replace everything from $w$ through that departure by the new free bond $w\to l$ and keep the rest. This still saves at least one. In particular no assumption about preservation of the reached set is needed.

**Wall location.** For $i=0$ the trit crosses the boundary of $X$ in the cleaned tiling. In the forward case $w$ is inside and $z$ outside. In the reversed case the jewel is the original $q$ outside. The nonjewel endpoint is the original $w$ inside. Its bonded neighbour $a$ is inside too. In original colours $a$ is black, so its neighbour $r$ is inside. The old centre is $a$ or bonded to $r$, hence inside.

This proves SL. After the initial double removals repeat §§2–3, recomputing the distance each time. The integer $K$ decreases until the original search succeeds. The number of trits is at most the initial $K$, itself at most $(\|m_1-m_2\|_1-1)/2$ by a Manhattan path. This is a bound for the constrained slab only.

## 4. Why the other slab can follow any simple path

**Free slab.** Suppose just the two inner cells at $m_1,m_2$ are missing, with opposite site colours. Every tiling reaches the tiling consisting of any specified simple path between them and jewels off it. The path uses the exterior floor on odd edges and the inner floor on even edges, numbering from one.

After double removal the bonds form one simple path between the omissions and disjoint simple cycles, alternating floors. The path has odd length. Within any component choose a tiling maximizing jewels. It has no double. Two perpendicular consecutive steps can be interchanged by a trit if the other corner is a jewel. A U consists of a straight run of length $l\ge1$ with one step at each end extending to the same side. It is clear if the $l-1$ intermediate sites on the parallel inner row are jewels. Slide the first leg along that row by $l-1$ successive corner trits. The two legs now flip on their common floor, doubling the remaining run edge on the other floor. Removing the double gains two jewels. Thus there is no clear U at a maximum.

**Finding clear U's.** We detail the geometry to account for enclosing cycles. A chord is a unit grid edge between nonconsecutive vertices of the same curve. For a simple orthogonal polygon with $r$ reflex vertices there are $r+4$ convex ones. After merging straight runs at least four sides have two convex ends, since at most $2r$ sides touch a reflex vertex. If a chord closes a curve segment to a polygon, discard the side containing the chord and its two neighbours. A remaining convex-ended side and one unit of each leg make a U of actual curve edges facing into the polygon.

An occupied intermediate site of that inner row gives a unit normal from the run, with open segment strictly inside the polygon. If the blocker belongs to the boundary segment, this is a new chord cutting off a strictly smaller polygon against that segment. This argument also works for a whole cycle without a closing chord. In particular an innermost cycle with no path inside has a clear U. Take a smallest-area piece cut off on the inside by one chord, or the whole interior if none. The complementary arc cannot be strictly inside that piece. No other curve can block there. Thus at a maximum all cycles enclose the whole path and are nested.

No enclosing cycle can have an exterior chord. Such a chord cuts off a pocket outside the cycle bounded by that chord and one arc. No other curve can enter through the unit chord or cross the arc. No other curve can lie entirely there since it would have to enclose the path. A smallest such pocket on that cycle gives a clear U by the polygon argument. Likewise the innermost enclosing cycle $C$ has no interior chord. One of the two pieces would miss the path and a smallest path-free piece would give a clear U.

There is no U of any cycle facing its exterior. Take a shortest one if present. A blocker on its inner row cannot be on that same cycle by the exterior-chord exclusion. It lies on a larger enclosing cycle. Follow a maximal segment of its bonds along the intermediate row sites. It cannot reach either leg, and cannot turn toward the occupied run. Its two ends must turn away, giving a shorter U on that larger cycle, facing its exterior since the original run is inside it. An isolated site is impossible by degree two. This contradicts the choice.

A nonmonotone path has a U, since consecutive runs along the same axis that reverse direction give one. It has a U unblocked by itself. Indeed if there is a chord, use the smallest-area polygon formed by a path subarc and a chord. A blocker on a tail of the path also contradicts minimality. Follow that tail to its attachment to the subarc. It stays inside the polygon up to the attachment, since it cannot cross the subarc or the unit chord. Together with the new unit normal and the portion of subarc to the attachment this gives a smaller chord polygon. Without a chord any U works. Finally a cycle blocking this U would give an exterior U by the preceding row-segment argument. Hence the path is monotone.

**Eliminating the innermost enclosing cycle.** Suppose $C$ exists. There are no consecutive reflex turns on it, as that would give an exterior U. Exactly four sides have two convex ends by the turning count. The four extreme coordinate lines supply one each. Between those sides the turns alternate, so the connecting portions are coordinate-monotone. In particular each horizontal or vertical line meets the open interior in an interval or the empty set. Each extreme side must have a path site one step inward, since otherwise it gives a clear U by chordlessness. Thus the bounding rectangle of $C$ extends that of the path by exactly one in each direction.

Translate and reflect so the path goes from $(0,0)$ to $(x,y)$ in east and north steps $E,N$. The southwest corner $(-1,-1)$ belongs to $C$. Both the west and south neighbours of the start are on $C$ by tightness of its bounds. The south neighbour cannot step north or south, so it steps west as well as east. The opposite corner follows the same way. Interchange axes if necessary so the first east step from the southwest corner uses the inner floor $I$, the first north step the exterior floor $F$. From the southwest corner the arc of $C$ starting east goes monotonically to the northeast corner.

At stage $i$ the path is at $P=(i,i)$ after $2i$ steps and has a next step on $F$ by odd length. Write $B=P-N$, $R=P+E$, $b=B+E$, $H=P+N$, $Q=R+N$. The following edges are present at entry.

~~~text
                H       Q

      P-E       P       R
       | F
      B-E---I---B---F---b
~~~

For $i>0$ the incoming path edge $(P-E)P$ is on $I$. Entry at zero was proved above.

* If $R$ is off $C$, it is interior because it neighbours $P$. Hence $i<x$. Bring the next east step of the path forward to $P$ by corner trits. The new column segment from $R$ to its first meeting with the old path is interior by the interval property and unused up to that meeting by monotonicity. Flip $PR,Bb$ on $F$ to $PB,Rb$. Flip $PB,(P-E)(B-E)$ on $F$ to the two east-west edges. This doubles $(B-E)B$ at zero or $(P-E)P$ later. Remove the double.
* If $R$ is on $C$, chordlessness forces $bR$ on $I$ and the path goes to $H$. If $Q$ is on the path it follows $H$ immediately, and $C$ must continue east from $R$. These are exactly the entry edges for $i+1$.
* Otherwise, still with $R$ on $C$, bring its next north step forward to $R$. Such a step exists because $H$ is interior. If $Q$ is on $C$ it already follows $R$ by chordlessness. If not, the row from $Q$ up to the first point of the southeast arc at that height is interior before that point, by the interval property and the position of $H$. The path ends at $H$ or goes north from there, so the required sites are jewels. Corner trits suffice. Flip $PH,RQ$ on $F$ to $PR,HQ$, then $PR,Bb$ to $PB,Rb$. Remove the double on $Rb$.

Each continuation consumes two steps and every exit contradicts maximality. There is no enclosing cycle.

We have reached a monotone path plus jewels in every component. All monotone paths with fixed endpoints are joined by swapping adjacent perpendicular steps, since the alternate intermediate site at that distance from the start is unoccupied by the path. This proves connectivity, and every specified simple path plus jewels is itself a tiling. The argument includes a one-site-wide base, where there are no cycles after double removal and the path is unique.

## 5. Cancellation in the window

Number the floors $0,1,2,3$. A crossing joins floors 1 and 2. A hole in floor 0 or 3 is a cell kept out of the window tiling. Suppose $D=2$ and $2D>|H_0|+|H_3|$. After removing the crossing cells, each slab has even size, so each hole count is even. Up to reflection the counts are $(0,0)$ or $(2,0)$. Checkerboard balance in the hole-free upper slab forces opposite crossing colours. Balance in the lower slab then forces opposite hole colours when present.

Apply SL to the lower slab if it has holes, and use the no-hole count in §1 otherwise. Take a simple path from the **original** successful search. The even-numbered edges are supported on floor 1 by actual dominoes or by two lower jewels. Apply §4 to the upper slab to put this exact path there. Both preparations keep the crossing and hole positions fixed.

1. On each even edge missing its floor-1 domino flip the two supplying lower jewels into a double. The even edges are disjoint and cover precisely the internal sites.
2. On each even edge flip the copies on floors 1 and 2 into two crossings.
3. On each odd edge flip its two crossings into copies on floors 1 and 2. The path has odd length, so these edges cover every site of the path exactly once.

All crossings have disappeared. For a single-edge path just the final flip is needed. This proves the window theorem, allowing the intermediate increases of $D$ permitted by LLW.

## 6. Checks and scope

Run in `code/slab/` with assertions enabled. The programs use only the standard library.

~~~text
python -B slab_check.py
python -B slab_window.py
~~~

[slab_check.py](../code/slab/slab_check.py) enumerates every tiling of the constrained slab on which the search fails, with both same-colour coincidences allowed. Adjacent crossings and adjacent holes cannot occur on failure, by §1, and are skipped. After removing doubles it tries every tight step at each positive cost, follows the staircase of §2 and tests every bond choice at its jewel. It checks that the trit of §3 exists, crosses a cost level, introduces no double and strictly lowers $K$. It then follows one push and repeats until the original search succeeds. Finally it rebuilds the successful path, installs the upper tiling of §4 and replays the cancellation of §5.

| Base | Failing starts | Opened by removing doubles alone |
|---|---:|---:|
| 2×5 | 2 | 2 |
| 3×4 | 2 | 2 |
| 3×5 | 60 | 60 |
| 4×4 | 3,136 | 2,904 |

The other 232 starts on 4×4 need trits, and all pass. They use only the direct push with no staircase. The program therefore also checks 50 larger slabs with $K\ge2$, stored in `samples.json`: 25 on 8×8 and 25 on 10×10. Their validity is checked from the cells. All pass, with both kinds of push and up to five staircase steps in a row.

[slab_window.py](../code/slab/slab_window.py) enumerates the free slab of §4 at every pair of opposite-colour crossings. Every pair gives a single component.

| Base | Crossing pairs | Free-slab tilings |
|---|---:|---:|
| 1×8 | 16 | 97 |
| 2×5 | 25 | 2,155 |
| 3×4 | 36 | 12,420 |
| 3×5 | 56 | 132,208 |
| 4×4 | 64 | 335,712 |

**Scope.** The proof uses exactly the two balanced omissions per floor to exclude exterior exits on failure. With more holes such exits can occur ([GROWTH §4](GROWTH.md)). The window lemma with $D\ge4$ is open. The general box question is answered by another method in [EVERYBOX](EVERYBOX.md).
