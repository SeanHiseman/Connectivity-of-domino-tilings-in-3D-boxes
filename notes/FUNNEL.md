# The twist funnel holds in every two-floor box

2026-12-19. Hand proof, no outside review. Run the programs from `code/twist/`.

**Theorem.** In every flip component of an $a\times b\times2$ box with positive twist, **every tiling maximizing the number of vertical dominoes in that component has a down-trit**. For negative twist the same statement holds with an up-trit. In particular F holds for rectangles.

There is a short constructive alternative to finding a maximum. If the twist is positive and there is no down-trit, at most three flips suffice to add two vertical dominoes without removing any. Repeat. There are at most $\lfloor ab/2\rfloor$ such increases.

## 1. Bend signs

Write $B(p),T(p)$ for the unit vectors from a base site $p$ to its bottom and top partners. At a vertical domino (a jewel) put both vectors equal to zero. A bend has perpendicular partners. Its sign is $\det(B(p),T(p))$, with east followed by north positive. By the vertical shade formula,

$$
4\operatorname{Tw}=\sum_p \det(B(p),T(p)).
$$

Indeed, only horizontal dominoes on different floors with intersecting projections contribute. A perpendicular pair shares exactly one site. The two parity factors at that site are opposite and the upper vector comes first in the shade determinant, giving the displayed order. Parallel pairs contribute zero. See Milet–Saldanha, [Definition 3.4 and Theorem 1](https://arxiv.org/abs/1410.7693), also for invariance under flips. Thus positive twist forces a positive bend.

Fix a bend at $p$, write $u=B(p)$, $v=T(p)$ and $\epsilon=\det(u,v)$. Name the other sites of the square as follows.

~~~
s = p+v       q = p+u+v
    |             .
    | top         .
    p ----------- r = p+u
         bottom
~~~

**The rectangle is used here.** Both $r$ and $s$ exist, so $q$ exists too. Its two coordinates occur among those of $r,s$. This implication is needed at every bend considered below. A hole-free base can lack $q$.

If $q$ is a jewel, the trit replaces the bottom $pr$, top $ps$ and jewel $q$ by bottom $rq$, top $sq$ and jewel $p$. It changes twist by $-\epsilon$. To check the sign, the combined determinant at $p,q$ goes from $\epsilon$ to $-\epsilon$. At $r$ the change is $\det(v+u,T(r))=-\epsilon$ since $T(r)$ is $u$ or $-v$. At $s$ it is $\det(B(s),u+v)=-\epsilon$ since $B(s)$ is $v$ or $-u$. The total change is $-4\epsilon$.

## 2. What can block a bend?

Suppose there is no sequence of at most three flips that adds two jewels without removing any. In particular there is no doubled edge (a common bottom and top edge), since a single vertical-plane flip replaces it by two jewels.

Take a positive bend $p$ and assume there is no down-trit anywhere. By §1, $q$ is occupied horizontally on both floors.

1. **An edge back into the square.** If $B(q)=-u$, then bottom $qs$ and $pr$ flip to $ps$ and $rq$. The edge $ps$ is now doubled. If $T(q)=-v$, flip top $qr$ and $ps$ to $pr$ and $sq$, doubling $pr$. Either way a vertical-plane flip gives the forbidden increase. The other two backward possibilities, $B(q)=-v$ and $T(q)=-u$, are impossible because $r$ is already paired on the bottom and $s$ on the top.
2. **The same bend.** Both directions at $q$ now lie in $\{u,v\}$ and they differ. If $(B(q),T(q))=(u,v)$, we have another positive bend one step farther along the diagonal $u+v$.
3. **The opposite sign.** Otherwise $(B(q),T(q))=(v,u)$. At $r$, the top direction is either $u$ or $-v$ since $p$ and $q$ already have top partners. If it is $u$, flip the parallel top edges starting at $r$ and $q$ to create top $rq$. Now case 1 gives a doubled edge after one more floor flip. Similarly at $s$ the bottom direction is either $v$ or $-u$. If it is $v$, flip the parallel bottom edges starting at $s$ and $q$ to create bottom $sq$, again reducing to case 1. Including the vertical-plane flip costs three flips. Thus the only remaining possibility is
   $$
   (B(r),T(r))=(B(s),T(s))=(-u,-v).
   $$
   Both are positive bends, one on each neighbouring diagonal.

Every floor flip above uses two actual parallel dominoes. Even at the boundary, the two other corners of such a flip are supplied by the partners themselves.

## 3. The finite extremum

If any positive bend exists, fix its ordered pair $(u,v)$ and consider **all** bends with directions $(u,v)$ or $(-u,-v)$. Among them maximize $p\cdot(u-v)$. On this outermost diagonal choose a bend with directions $(u',v')$ and take the last such bend in the direction $u'+v'$ (maximize $p\cdot(u'+v')$ among those with this same ordered pair on that diagonal).

Case 2 is impossible by the second maximum. In case 3 both new bends belong to our set. Their transverse coordinates differ from that of $p$ by $+1$ and $-1$ in some order, contradicting the first maximum. Case 1 was already excluded. This proves that under the two assumptions of §2 there are no positive bends.

The theorem and the constructive procedure follow. Interchanging the floors reverses every determinant, preserves the vertical count and interchanges up and down. The argument actually applies to either sign of bend regardless of the total twist. At twist zero a vertical maximum outside the all-vertical component must offer **both** signs of trit. Indeed, otherwise both bend counts vanish. Without doubles, the remaining horizontal edges would form straight cycles, impossible in a finite rectangle.

## 4. The 16 trits and the old example

In [duplex.txt](../code/twist/duplex.txt) there are 54 positive bends. Of them, 26 lead to the same bend, 12 to two reverse bends and 16 to a missing fourth site. In the vertical completion the latter sites $q$ and the bends $p$ are exactly

| $q$ | Range | $p-q$ |
|---|---|---|
| $(i,8-i)$ | $1\le i\le7$ | $(1,1)$ |
| $(i,22-i)$ | $7\le i\le13$ | $(-1,-1)$ |
| $(1,13)$ | one | $(1,-1)$ |
| $(13,3)$ | one | $(-1,1)$ |

Each new jewel moves from $q$ to $p$ by §1. All have even colour and go from winding zero to $-1$. This accounts for both the sign and the increase in absolute winding area recorded in [DUPLEX.md](DUPLEX.md). A different exterior that blocks these trits must allow some other down-trit or the increase of §2, possibly far from the seam. Iteration is allowed to change the original gadget.

## 5. Exhaustive checks of the proof

Run `python check_funnel.py`, `python check_bends.py` and `python socks.py rect a b --bends`. The first reproduces the baseline including the 26 positive tilings with at most two flips on $2\times4\times4$. The second checks §4 against the actual trit neighbours. The third tests the proof while doing the original exhaustive enumeration of [DUPLEX.md §3](DUPLEX.md). It reverses the sign of the stored heights to use even-positive colour, reconstructs both floor matchings, and checks the determinant sum, every fourth corner, the trit calculation, the flips producing a double, and both propagation cases. For each sign present some bend must end in a trit or a double-producing move. This last test is on individual socks, before joining their flip components. Doubled edges are already immediate gains, so it suffices to inspect the all-jewel representative of each projection.

All lengths in the following ranges passed. Counts are for the last length only. The five case columns count bends of both signs. The flip columns count floor flips before the final vertical-plane flip.

| Base | Socks | Trit | One flip | Two flips | Same bend | Two reverse bends |
|---|---:|---:|---:|---:|---:|---:|
| 3×3 to 3×11 | 2,851,443 | 8,346,352 | 36,134,368 | 3,442,056 | 0 | 0 |
| 4×4 to 4×8 | 3,670,107 | 8,682,480 | 49,423,496 | 3,695,432 | 591,992 | 262,256 |
| 5×5 to 5×6 | 1,559,149 | 3,738,144 | 19,099,424 | 1,572,848 | 251,296 | 124,816 |

The [SAT table](TWIST.md) is uncertified evidence only. No SAT conclusion or enumeration result is a premise of the theorem.

## 6. What survives on three floors?

The fourth site still exists, but the two-floor dichotomy is lost. At a bottom-middle bend, $q$ may have a middle-top vertical domino and a bottom horizontal partner. That gives neither the required jewel nor two horizontal directions. The third floor also contributes to the shade sum.

**Maximizing verticals alone fails.** Run `python check_three_min.py`. The $3\times6\times3$ partner array in `example()` has twist $+1$, 16 verticals and no down-trit. A middle floor of 18 cubes leaves an even number of horizontal endpoints, so a higher vertical count would have to be 18. At 18 every column has only one horizontal partner and the shade sum vanishes. Thus the example really maximizes verticals in its positive component. The flip on indices $\{1,4,19,22\}$ exposes a down-trit on $\{19,21,22,36,37,39\}$, using $x+3y+18z$.

**A finite test for F.** In a hypothetical countercomponent choose a tiling maximizing the number of verticals, then minimizing the number of lower-gap verticals, then minimizing the number of $x$ dominoes. It must survive all the following exclusions.

* A horizontal edge doubled across adjacent floors gives two verticals. A floor flip exposing such a double also gives a gain.
* Two adjacent lower-gap verticals with a top edge joining their sites can be shifted to the upper gap. Flip the verticals into two horizontal edges, then flip the middle and top edges into verticals.
* A pair of parallel $x$ edges in a floor square can flip to $y$.
* A down-trit now or after one flip contradicts the choice of component. For each trit use the adjacent-floor bend sign from §1. The sign depends only on the oriented trit shape by Milet–Saldanha Theorem 1(ii), and all eight configurations were checked in the baseline. To recognize a trit exposed by a flip, replace one of its three required dominoes by the pair that flips to produce it. A flip cannot create two of the requirements because they have distinct axes. Incompatible sets never occur in a matching.

Run `python three_min.py a b`. It branches on the first free cube in $(y,x,z)$ order. Each edge is indexed by the order of its earlier endpoint, breaking ties within that endpoint. Chosen indices increase, so a forbidden set is tested when its last bit is chosen. The signed contribution to four times twist of a pair of horizontal edges with common site and partner directions $d_z,d_h$ for $z>h$ is $(-1)^{z+h}\det(d_z,d_h)$. Charge it to the later bit. Given the free cubes, only earlier bits appearing in a test or pair with a future bit can affect the suffix. Memoizing with those bits therefore preserves both the count and maximum remaining sum.

If the maximum is positive, a second traversal keeps exactly those prefixes whose accumulated sum plus the best available suffix can be positive. For each positive leaf the program looks for two flips exposing a down-trit, then replays those flips with `landscape.moves` and recomputes twist after the trit. A survivor would require further investigation. Negative components are covered by reflection.

The brute-force comparison in `check_three_min.py` checked the predicates and determinant sums on all 1,845 tilings of $2\times4\times3$ and 117,805 of $3\times4\times3$. The surviving counts were 4 and 19, matching the dynamic program. The original `three.py 4 4` also reproduced 37 components and no failures among 10,885,344 tilings.

| Three-floor base | Survivors at last length | Max twist | Positive survivors | F failures |
|---|---:|---:|---:|---:|
| 3×4 through 3×60, even lengths | 137,409,634,502,125,257,197,798,554 | 0 | 0 | 0 |
| 4×4 through 4×50 | 273,471,601,566,363,542,912,216,491,464,153 | 0 | 0 | 0 |
| 5×6 through 5×16, even lengths | 9,652,137,945,741 | 0 | 0 | 0 |
| 5×18 | 535,222,888,677,862 | 1 | 12 | 0 |
| 5×20 | 29,678,440,546,735,776 | 1 | 806 | 0 |
| 6×6 through 6×10 | 4,735,535,347 | 0 | 0 | 0 |

These are finite computational checks. Survivors need only satisfy the necessary local conditions. They need not be actual lexicographic minima. In particular the two long width-five runs do not disprove a one-flip assertion at true minima.

## 7. Reread and limits

I rechecked the two-floor proof from the partner directions. The trit also changes the contributions at $r,s$. Each contributes $-\epsilon$ to the change. In case 3 the first flip creates precisely the edge used by the second. Both occur before creating the two verticals. The first maximum uses a **fixed** transverse vector even for a reversed bend. The second maximum fixes the ordered pair, so it cannot switch direction along the diagonal. The sole geometric implication requiring a rectangle is the existence of $q$.

I found no remaining gap in sections 1–3. A second check re-derived sections 1–3 step by step and found no gap either. Its black-box test `python review_rect2.py a b` uses only `landscape.py` and checks the twist formula, the trit at every vertical maximizer, both trit signs at twist zero and the three-flip claim. It passed on every a×b×2 box through 3×7 and 4×5. The proof has no outside review. The three-floor program has small-box cross-checks but no independent certification of its large counts. F on all three-floor boxes, F in higher boxes and connectivity of the zero-twist components in general remain open here.

**Next question.** At a true three-floor minimum in §6, can a bend obstructed by a vertical in the other gap always be replaced by another bend farther out, a better representative, or an exit after flips? The 3×6 example requires a setup move. The 5×18 and 5×20 tests show why a search based only on the listed local exclusions should permit at least two.
