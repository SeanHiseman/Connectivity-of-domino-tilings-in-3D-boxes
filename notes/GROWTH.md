# Sealed sets in stuck windows

2026-12-21. Hand proofs and finite computations, no outside review. Run the programs from `code/growth/` with assertions enabled. They use only the standard library. Random and adversarial searches are evidence only.

This note studies the window lemma LLW of [EXCESS §1](EXCESS.md#1-the-reduction): in four floors over a base, with holes allowed in the two outer floors, positive excess $e=2D-|H_0|-|H_3|$ should let flips and trits lower the number $D$ of middle crossings. LLW on every base would prove that every even-volume box is connected. It is open.

**Results.**
* **A rule that fails (§2).** A four-stage local rule, applied repeatedly, lowers $D$ at every window with $e>0$ on 2×3, 2×4, 3×3, 2×5 and 2×6. On 3×4 it fails at exactly 22 of 4,222,966,609 windows, 4 up to symmetry. LLW itself holds there.
* **Growth (§3).** When the cancellation search fails, it leaves one sealed set for each colour. On all of 2×3, 2×4, 3×3, 2×5, 2×6 and 3×4, at most two moves besides planar flips reach a cancellation or raise the pair (size of the sealed sets, number of jewels). This proves LLW on these bases by exhaustion. No failure was found on larger bases, while windows with $e\le0$ fail quickly.
* **Exits (§4, by hand).** Positive excess forces more inner than exterior dominoes to leave a sealed set. The sites next to an inner exit can be rearranged without losing any reached site. Five explicit openings follow.
* **No fixed number of moves (§5).** Hole-free windows with positive excess exist in which no walk of five moves raises the pair or reaches a cancellation.
* **Conjecture G (§6)** combines these statements and implies LLW.

The boxes covered by the exhaustive cases have a side of length at most 3 and were already known to be connected.

## 1. Windows as five edge sets

A **slab** is floors 0–1 or floors 2–3, a **crossing** is a vertical domino between floors 1 and 2, and a **jewel** is a vertical domino inside a slab. Let $M$ be the set of crossings. Let $I,J$ be the horizontal dominoes of the inner floors 1 and 2, and $O,P$ those of the exterior floors 0 and 3, all seen as edges of the base. A window is the same thing as a choice of

* matchings $I$ and $J$ that avoid $M$;
* a matching $O$ inside $\mathrm{cov}(I)\cup M$ and a matching $P$ inside $\mathrm{cov}(J)\cup M$.

The sites of $\mathrm{cov}(I)\cup M$ missed by $O$ are the holes of floor 0, and the sites outside $\mathrm{cov}(I)\cup M$ are the jewels of the lower slab. The upper slab is similar. Counting gives $|H_0|=2|I|+|M|-2|O|$ and the same for floor 3, so
$$e/2=|O|+|P|-|I|-|J|.$$

An edge is **available** in a slab if it lies in the inner matching or joins two jewels, and **jointly available** if this holds in both slabs. Colour the base by $x+y$. The **search** starts at all black crossings, passes from a reached black site to all its neighbours, and from a reached white site only along jointly available edges. If it reaches a white crossing, flips alone lower $D$ by 2 ([EXCESS](EXCESS.md#2-certifying-the-window-lemma-on-one-base), Lemma 4). This is a **cancellation**. Otherwise the reached set $X_b$ is **sealed** and the window is **stuck**. $X_w$ is the set reached from the white crossings with the colours exchanged. One search succeeds exactly when the other does.

The moves that keep $D$ are planar flips (two horizontal dominoes on one floor), making or removing a **double** (two jewels, or the same edge on both floors of a slab), trits inside a slab, and **hops** (trits that move a crossing). They keep the holes and $e$.

The search depends only on $(M,I,J)$. This makes exact counts quick ([count.py](../code/growth/count.py)). "Longer" counts the windows with no adjacent crossings and no double that still have a cancellation.

| Base | Windows with $e>0$ | Adjacent crossings | Else a double | Longer | Remaining |
|---|---:|---:|---:|---:|---:|
| 2×3 | 13,568 | 12,992 | 336 | 164 | 76 |
| 2×4 | 805,982 | 784,872 | 16,358 | 3,196 | 1,556 |
| 3×3 | 7,226,056 | 7,009,936 | 175,960 | 33,336 | 6,824 |
| 2×5 | 47,076,256 | 46,250,634 | 718,308 | 75,662 | 31,652 |
| 2×6 | 2,752,440,163 | 2,721,694,123 | 28,228,336 | 1,897,868 | 619,836 |
| 3×4 | 4,222,966,609 | 4,144,678,185 | 70,670,218 | 6,105,890 | 1,512,316 |
| 2×7 | 160,966,626,935 | 159,847,055,007 | 1,061,122,082 | 46,377,002 | 12,072,844 |
| 3×5 | 2,432,294,362,666 | 2,410,727,760,234 | 20,464,233,612 | 949,922,732 | 152,446,088 |
| 4×4 | 24,577,483,791,744 | 24,396,494,540,312 | 172,646,759,060 | 7,194,465,566 | 1,148,026,806 |

## 2. A local rule and its counterexample on 3×4

In the projection of one slab, a **plain arc** is a path from one crossing to another whose edges alternate between the exterior and the inner floor. If the other slab also offered every inner edge of the arc, the arc would give a cancellation. An inner edge can be **supplied** by a set of dominoes of the other slab in the 2×3 patch around that edge (the edge and the two parallel rows beside it) if moves inside the cells of this set produce the edge on the inner floor.

**The rule.** Take a window with $e>0$.
1. If two crossings are adjacent, flip them, which lowers $D$. If there is a double, flip it, which gains two jewels.
2. Otherwise make at most one preliminary move: a double or a trit inside one slab.
3. Then use planar flips and hops.
4. Finish with a cancellation, or supply all inner edges of one plain arc from disjoint sets of dominoes and cancel along it.

The rule **fails** at a window without adjacent crossings or doubles if no choice in stages 2 and 3 reaches stage 4.

| Base | Windows tested | No preliminary move | One | Rule fails |
|---|---|---:|---:|---:|
| 2×3 | all 76 | 76 | 0 | 0 |
| 2×4 | all 1,556 | 1,516 | 40 | 0 |
| 3×3 | all 6,824 | 6,768 | 56 | 0 |
| 2×5 | all 31,652 | 30,664 | 988 | 0 |
| 2×6 | all 619,836 | 602,836 | 17,000 | 0 |
| 3×4 | all 1,512,316 | 1,489,202 | 23,092 | **22** |
| 2×7 | every 16th, 754,820 | 737,316 | 17,504 | 0 |
| 3×5 | random, 39,895 | 39,472 | 423 | 0 |
| 4×4 | random, 40,127 | 39,768 | 359 | 0 |

**Counterexample.** The following window on 3×4 has $D=4$ and $e=4$, and the rule fails. Floors 0 to 3 are drawn from left to right. `<>` and `^v` are horizontal dominoes, `u` and `d` the lower and upper cell of a vertical one, and `o` a hole.

~~~text
ou^   udu   dud   ^do
u^v   d<>   <>u   v^d
^vu   <>d   u<>   dv^
vuo   udu   dud   odv
~~~

The symmetries of the rectangle and the reversal of the floors sort the 22 failures into 4 classes, of sizes 8, 8, 4 and 2. [windows.json](../code/growth/windows.json) has one window from each. In each of the four:
* two preliminary moves suffice, with planar flips and hops between them;
* the shortest walk to a smaller $D$ has five moves: trit, flip, trit, trit, flip.

[rule.py](../code/growth/rule.py) finds the failures. [check.py](../code/growth/check.py) `rule` confirms these four windows with separate code that applies the rule to dominoes and finds every supply by a fresh search.

## 3. The sealed sets grow

Planar flips can form long chains before a useful move. So call two windows equivalent if planar flips connect them. A **planar class** is an equivalence class. It fixes $M$, the holes, the numbers of jewels and dominoes on each floor, and $e$. For a class in which no member has a cancellation, a **stuck class**, let
$$\Phi=\max\bigl(|X_b|+|X_w|\bigr)$$
over its members. This $\Phi$ is unrelated to the one in EXCESS. The **depth** of the class is the least number of other moves, with free planar flips between them, that reach a cancellation or a lexicographically larger pair $(\Phi,\text{jewels})$.

| Base | Stuck classes with $e>0$ | Depth 1 | Depth 2 |
|---|---:|---:|---:|
| 2×3 | 108 | 108 | 0 |
| 2×4 | 3,468 | 3,468 | 0 |
| 3×3 | 15,112 | 15,112 | 0 |
| 2×5 | 97,784 | 97,784 | 0 |
| 2×6 | 2,564,976 | 2,564,976 | 0 |
| 3×4 | 4,389,616 | 4,389,612 | 4 |

**Corollary (by exhaustion).** LLW holds on these six bases. *Proof.* Every step keeps $D$, the holes and $e$, and the pair is bounded. So a cancellation is reached after finitely many steps. ∎

**Larger bases (evidence).**
* Random stuck windows with $e>0$ and no double, 39,895 on 3×5 and 40,127 on 4×4, all have depth 0 or 1. Depth 0 means that planar flips alone reach a cancellation.
* [adversary.py](../code/growth/adversary.py) searches by annealing for classes of large depth. On 4×4, 4×5, 4×6, 5×5, 5×6 and 3×6 it evaluated 510,718 classes with $e>0$. It met five classes of depth 2, all on 3×6, and none of larger depth.
* **Excess matters.** With $e\le0$ the same search quickly finds classes on 4×4, 4×5 and 4×6 from which no walk that keeps $D$ reaches a cancellation or a larger pair. `check.py variants` confirms one with $e=-2$ on 4×4, which reaches only five classes.

**Statements that fail.** `check.py variants` verifies one window for each of the first three rows.

| What should grow | Outcome |
|---|---|
| $X_b$ by inclusion, along walks that never lose a site of $X_b$ | False on 4×4 |
| $X_b$ and $X_w$ together by inclusion, in the same sense | False on 2×6 |
| $\Phi$ or the jewels with neither falling, if no double may be created | False on 3×4 |
| $(\Phi,\text{jewels})$ in a number of moves bounded for all bases, planar flips counted | False (§5, checked through five moves) |

The four classes of depth 2 on 3×4 include the window of the third row.

## 4. Exits of a sealed set

Take a stuck window and let $X=X_b$. The statements for $X_w$ follow by exchanging the colours. Every neighbour of a black site of $X$ is in $X$, so each domino that leaves $X$ has its white end in $X$ and its black end outside. An **inner exit** is an edge $wq$ of $I$ or $J$ with $w\in X$ white and $q\notin X$ black. Write $I(w)$ for the partner of $w$ in $I$, and similarly for the other matchings.

**Lemma 1 (exits).** Let $f_z$ be the number of dominoes of floor $z$ that leave $X$. Then
$$(f_1+f_2)-(f_0+f_3)=\frac e2+\#\{\text{black holes outside }X\}+\#\{\text{white holes in }X\}.$$
If $e>0$, some white $w\in X$ has, in at least one slab, its inner partner outside $X$ while its exterior partner is in $X$ or missing.

*Proof.* Let $X$ have $B$ black and $W$ white sites, let $c$ be the number of black crossings, and let the lower slab have $j_b$ black and $j_w$ white jewels in $X$. No white site of $X$ is a crossing, and every black crossing is in $X$. Dominoes with both ends in $X$ cancel in $B-W$. Hence
* on floor 1, $B-W=c+j_b-j_w-f_1$;
* on floor 0, $B-W=j_b-j_w+h_b-h_w-f_0$, where $h_b,h_w$ count the black and white holes of floor 0 in $X$.

So $f_1-f_0=c-h_b+h_w$. The upper slab gives the same with floors 2 and 3. Add the two equations. By Lemma 3 of [EXCESS](EXCESS.md#2-certifying-the-window-lemma-on-one-base), $2c$ minus the number of all black holes is $e/2$. This gives the identity.

The left side is a sum over the white sites of $X$ of the inner minus the exterior dominoes leaving there. If $e>0$, some term is positive, and at that site one slab contributes an inner exit without an exterior one. ∎

**Lemma 2 (free sites).** Call a site **free** if no edge at it is jointly available. Let $wq\in I$ be an inner exit. Then $w$ and $q$ are free. If $p=J(w)$ exists, it is free and not in $X$. If $r=J(q)$ exists, it is free.

*Proof.* The sites $w,q$ are covered by $I$, so $wq$ is the only edge at either of them available in the lower slab. It is not available in the upper slab, since otherwise the search would enter $q$. So $w$ and $q$ are free, and $p\ne q$. The only edge at $p$ available in the upper slab is $pw$, which is not available in the lower one. So $p$ is free. It is black and not a crossing, so the search could enter it only along a jointly available edge. Hence $p\notin X$. The proof for $r$ is the same as the proof that $p$ is free. ∎

**Lemma 3 (openings).** Change the upper slab by moves that alter the inner partner of a site, or whether it is a jewel, only at free sites. Then the search succeeds afterwards, or neither $X_b$ nor $X_w$ loses a site. If moreover $wq$ becomes available in the upper slab, then the search succeeds or $X_b$ gains $q$. This happens in each of these cases.

1. **Doubles.** Each of $w,q$ is an upper jewel or lies in a double of the upper slab. Remove the doubles.
2. **Parallel flip.** $p$ and $r$ exist and are adjacent. Flip $wp,qr$ to $wq,pr$.
3. **Trit onto the exit.** One of $w,q$ is an upper jewel, and the other, $u$, has $J(u)=t$. In the unit square on $w,q,t$ with fourth corner $g$, $P$ contains $tg$. The trit puts $wq$ into $J$ and the jewel at $t$.
4. **Trit to a jewel.** One of $w,q$ is an upper jewel. The other, $u$, has $J(u)=t$ and $P(u)=s\ne t$, and the fourth corner $g$ of the unit square on $u,t,s$ is a free upper jewel. The trit moves the jewel from $g$ to $u$.
5. **Double, then flip.** One of $w,q$, say $v$, is an upper jewel. The other, $u$, has $J(u)=t$, and the fourth corner $g$ of the unit square on $u,v,t$ is a free upper jewel. Make a double on $vg$, then flip $ut,vg$ to $uv,tg$.

*Proof.* Neither end of a jointly available edge is free. So the inner partners and jewels at its ends do not change in the upper slab, the lower slab is fixed, and the edge stays jointly available. The crossings do not move. So both searches reach at least what they reached before. If $wq$ is available, the search enters $q$ from $w$.

In each case the inner partners and jewels change only at $w,q,p,r$ and, in cases 4 and 5, at $g$. Lemma 2 covers the first four sites, and $g$ is free by assumption. All other changes concern exterior partners. ∎

**Coverage.** [openings.py](../code/growth/openings.py) asserts Lemma 1 for $X_b$ at every window it tests, and Lemmas 2 and 3 for both sealed sets at every opening it finds. It counts the windows with $e>0$ that have an opening. Here and in §2 the samples are weighted by symmetry.

| Base | Stuck windows | With an opening | Stuck classes | Some member has one |
|---|---:|---:|---:|---:|
| 2×4 | 6,312 | 98.6% | 3,468 | 99.8% |
| 3×3 | 42,784 | 90.5% | 15,112 | 99.2% |
| 2×5 | 240,900 | 98.0% | 97,784 | 99.5% |
| 2×6 | 81,280 (every 101st) | 98.0% | 25,512 (every 101st) | 99.7% |
| 3×4 | 823,840 (every 23rd) | 94.8% | 43,558 (every 101st) | 99.1% |

## 5. No fixed number of moves suffices

**Proposition 4 (checked for the parameters listed).** There is a hole-free window with $D=2$ and $e=4$ in which no walk of at most $n$ moves that keep $D$, planar flips included, reaches a cancellation or raises $(|X_b|+|X_w|,\text{jewels})$.

| $R$ | $k$ | Box | $n$ |
|---:|---:|---|---:|
| 2 | 9 | 46×45×4 | 1 |
| 3 | 11 | 56×55×4 | 2 |
| 4 | 15 | 74×73×4 | 3 |
| 6 | 21 | 102×101×4 | 5 |

*Construction.* Use the directed curves of [LOOPS, Proposition 6.2](LOOPS.md) with these changes. Put the crossings at $p=(0,0)$ and $q=(-2(k+n+2)-1,\,-2(k+n+2))$. In each $k\times k$ square at $p$ draw only the $R$ outermost cycles and fill the rest with jewels. Repeat the squares around $q$ by the half turn that exchanges $p$ and $q$ and reverses the floors.

*Proof.* [frozen.py](../code/growth/frozen.py) checks that this is a tiling, that it is stuck with sealed sets equal to a crossing and its neighbours, and three further facts:
* no neighbour of $p$ or $q$ is a jewel;
* no move that keeps $D$ lies inside the square of Chebyshev radius $R$ about $p$ or $q$;
* *cut condition:* orient each horizontal domino from its cell with $x+y+z$ even to the other one. In every box of $n+1$ by $n+1$ sites and for each line between two rows or two columns, all dominoes that cross the line inside the box point the same way.

1. *Sealed sets.* Each move uses cells over one unit square. A move either is not inside a frozen square or uses a domino changed before. So after $m$ moves every changed site has distance at least $R-m+1$ from $p$ and $q$. For $m\le n<R$ this is at least 2. Since no neighbour of $p$ or $q$ is a jewel, a jointly available edge at such a neighbour lies in both inner matchings. So the dominoes at distance at most 1 decide the search and both sealed sets, and these do not change.
2. *Jewels.* Split a walk of at most $n$ moves into clusters with disjoint supports. Each lies over a box of $n+1$ by $n+1$ sites. The signed number of dominoes of a cluster that cross a line depends only on its cells. At the start it equals the unsigned number up to sign, by the cut condition. So the unsigned number cannot fall, and neither can the number of horizontal dominoes. With $D$ fixed and no holes, the jewels cannot increase. ∎

These windows satisfy LLW, since $D=2$ and there are no holes ([TWOCROSSINGS](TWOCROSSINGS.md)).

## 6. Conjecture G

A **clear U** and its shortening are defined in [TWOCROSSINGS §2](TWOCROSSINGS.md#2-two-elementary-moves). The shortening works at every $D$, stays in one slab and gains two jewels. Its number of moves grows with the length of the U.

**Conjecture G.** Take a stuck planar class with $e>0$. Then at least one of these holds:
1. some member has a slab with a clear U whose shortening does not lower $\Phi$;
2. at most two moves other than planar flips, with free planar flips between them, reach a cancellation or a larger pair $(\Phi,\text{jewels})$.

**Proposition 5.** Conjecture G on every base implies LLW on every base, and so the connectivity of every even-volume box. The same holds with any other bound in place of two.

*Proof.* Each step keeps $D$, the holes and $e$ and raises a bounded pair. So a cancellation is reached, which lowers $D$ by 2. Apply Theorem 2 of [EXCESS](EXCESS.md#1-the-reduction). ∎

Item 2 alone held in every test of §3.

## 7. Checks and programs

* **Two programs.** `check.py` shares no code with the others. It works on cells, dominoes and unit cubes. It has its own move list, search, planar classes and supplies. It confirms the windows of §2 and the first three failures of §3. `check.py compare` agrees with `growth.py` and `rule.py` on every class and window of 2×4, every 40th of 2×5 and every 1,500th of 3×4, one from each symmetry orbit of crossing sets. That is 542, 392 and 442 classes and 287, 128 and 157 windows.
* **One program only.** The full tables of §§1–4 come from the programs built on `window.py`.
* Outputs are in [out/](../code/growth/out). The counts of `adversary.py` depend on the speed of the machine.

| Program | Purpose |
|---|---|
| `window.py` | the edge-set model: search, moves, symmetries |
| `count.py AxB...` | the counts of §1 |
| `rule.py AxB workers [stride]` | the rule of §2 |
| `classes.py`, `growth.py AxB workers [stride]` | planar classes and the depths of §3 |
| `growth.py sample AxB N workers seed` | random stuck windows for §§2–3 |
| `adversary.py AxB seconds seed [-]` | adversarial search, with `-` for $e\le0$ |
| `openings.py AxB workers [strides]` | the lemmas and the coverage of §4 |
| `frozen.py R k n` | the windows of §5 |
| `check.py rule`, `variants`, `compare AxB stride` | the second program |
