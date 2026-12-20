# Crossing loops in boxes of every height

2026-12-20. Exhaustive computations, uncertified SAT samples (marked as such) and hand proofs of the twist identities in §5. No outside review. Run the programs from `code/twist/` with assertions enabled. They read and write `code/twist/six_out/`. `six_stress.py` and `six_taskd.py` need `python-sat`. SAT results without certificates are evidence only.

Stand an even-volume box on an even side, so it has $N=2k$ floors, and pair the floors $(0,1),(2,3),\dots$. Two-floor boxes are connected, so all stacks of two-floor tilings form one class. Hence **a box is connected if and only if every tiling reaches one in which no vertical domino joins two different pairs.** At height four this is the middle-cut reduction of [MIDDLECUT](MIDDLECUT.md). This note studies one measure for every height.

* **One-trit descent at every height tested.** For the measure $b=(E,-O)$ of §1, every flip component with $E>0$ in 15 boxes of 6 to 12 floors ($2.57\cdot10^{13}$ tilings) has a single trit edge to a component of smaller minimum (§2). A second program replayed an improving certificate for every such component. Three variants of the measure pass as well, except that one of them was not checked on 52 large components. Of these boxes, 3×3×6, 3×4×6, 3×3×8 and 3×3×10 have no side of length two.
* **Locality.** The improving move can be found near the outermost point of the crossing loops, in the four floors around one crossing level, and within horizontal distance 2 at all 2,988 exhaustive minimizers where this was measured (§3). The literal rule fails where the loop runs straight up through a pair at its nearest end. There the four-floor window at the nearest level can be stuck, with certified examples. Some window at another level of the run worked in every case tested, but this corrected rule fails in larger boxes (§6).
* **The four-floor rule is false.** LP1′ (§6) says that a minimizer improves inside the four floors around the level of the outermost loop vertex, with holes allowed in the outer floors. It held at all 117,757 qualifying windows cut from small boxes, but it is false: in certified 7×7×8 and 8×8×8 tilings that window has no move at all, while the windows two floors lower and higher improve. Without holes no fixed radius around the outermost vertex suffices either, for tilings that are not minimizers. The hole-free case of LP1′ is the one-trit conjecture of MIDDLECUT and stays open.
* **Twist accounting.** The twist splits exactly into the two-floor twists of the pairs and cross terms between pairs (§5). We prove the identities behind this split. The resulting enclosure count is not invariant under flips.

## 1. Crossing loops and the measure

**Slab curves.** In pair $j$, join each site to its partner on floor $2j$ and to its partner on floor $2j+1$. This is the two-floor projection of Milet and Saldanha. A site with a vertical domino inside the pair (a *jewel*) is isolated. A domino joining pair $j$ to the pair above or below is a *crossing*. Its site has only one horizontal partner in pair $j$, so it is the end of a curve. Every curve in pair $j$ is a closed cycle or an *arc* between two such ends. A site with crossings both below and above pair $j$ is a *through site* of pair $j$.

**Crossing loops.** A crossing between pairs $j$ and $j+1$ is an end in both pairs. Following arcs and crossings alternately gives closed curves through several pairs, the *crossing loops*. At a through site the loop goes straight up. Counting degrees gives these facts, which `loops.py` also checks on every tiling of 2×2×4, 2×3×4, 3×3×4, 2×2×6 and 2×3×6.

* Every crossing lies on exactly one crossing loop.
* Each loop has an even number of crossings.
* A tiling has no crossing loop exactly when it is a stack of two-floor tilings.

**Measures.** Let $E$ be the number of crossings, $O$ the number of jewels over all pairs, $D_g$ the number of crossings at the even gap $g$ (between floors $g-1$ and $g$), and $C=k\cdot ab-O-(\text{through sites})$ the number of sites on slab curves, summed over pairs. For a flip component $X$ and a potential $f$ let $m_f(X)$ be the lexicographic minimum of $f$ over $X$. We test four potentials.

| Potential | Value | Done when |
|---|---|---|
| $b$ | $(E,-O)$ | $E=0$ |
| $b'$ | $(E,C)$ | $E=0$ |
| $c$ | $(\min_g D_g,E,-O)$ | some even gap has no crossing (a cut) |
| $a$ | $(D_2,-O)$ | $D_2=0$ |

At height two, minimizing $b$ is maximizing the vertical count, the first step of the two-floor proof in [EXCURSION](EXCURSION.md). At height four $b=b'$ is the pair $(D,-O)$ of MIDDLECUT.

**Conjecture $P_N$** for a potential: every flip component that is not done has a trit edge to a component with smaller minimum. For $b$ or $b'$ it implies connectivity of the box by finite descent. For $c$ and $a$ it reduces the box to smaller boxes by a cut.

## 2. Exhaustive tests

"nd/fail" counts components not done and, of those, components with no trit edge to a component of smaller minimum.

| Box | Tilings | Flip comps | Trit edges | b | b′ | c | a |
|---|---:|---:|---:|---|---|---|---|
| 2×3×6 | 112,485 | 7 | 8 | 6/0 | 6/0 | 2/0 | 2/0 |
| 2×4×6 | 9,049,169 | 17 | 24 | 16/0 | 16/0 | 8/0 | 8/0 |
| 2×5×6 | 692,276,437 | 33 | 48 | 32/0 | 32/0 | 24/0 | 24/0 |
| 2×6×6 | 53,786,626,921 | 93 | 168 | 92/0 | 92/0 | 78/0 | 78/0 |
| 2×7×6 | 4,161,756,233,501 | 173 | 376 | 172/0 | 172/0 | 144/0 | 144/0 |
| **3×3×6** | 64,647,289 | 15 | 14 | 8/0 | 8/0 | 8/0 | 8/0 |
| **3×4×6** | 72,926,048,233 | 157 | 232 | 134/0 | 134/0 | 86/0 | 110/0 |
| 2×3×8 | 6,895,792 | 17 | 24 | 16/0 | 16/0 | 0 | 10/0 |
| 2×4×8 | 2,573,281,769 | 49 | 80 | 48/0 | 48/0 | 0 | 32/0 |
| 2×5×8 | 901,990,734,650 | 133 | 268 | 132/0 | 132/0 | 72/0 | 100/0 |
| **3×3×8** | 35,669,566,217 | 25 | 24 | 16/0 | z | 0 | 8/0 |
| 2×3×10 | 422,983,905 | 29 | 56 | 28/0 | 28/0 | 0 | 12/0 |
| 2×4×10 | 732,106,008,249 | 129 | 304 | 128/0 | z | 16/0 | 80/0 |
| **3×3×10** | 19,690,797,527,709 | 99 | 138 | 88/0 | z | 64/0 | 72/0 |
| 2×3×12 | 25,947,198,337 | 55 | 116 | 54/0 | z | 0 | 26/0 |

The last coordinate is the height. Every box is a single flip-and-trit class.

z: the sweep ran along the height, which does not compute $b'$. `six_check.py` enumerates each component up to its cap, computes $m_{b'}$ there and replays a certificate. So $b'$ is checked on every component of 3×3×8 and 3×3×10, but not on the 36 and 16 not-done components of 2×4×10 and 2×3×12 with more than $3\cdot10^5$ tilings.

**Minima of $b$** over the components not done: $(4,-13)$ for all 8 of 3×3×6; $(4,-14)$ for all 16 of 3×3×8; in 3×3×10, $(4,-15)$ 24 times, $(8,-17)$ 32, $(8,-19)$ 24 and $(8,-21)$ 8; in 3×4×6, nine values with $E\in\{4,6,8\}$. $b'$ separates the 3×3×6 cases: its minimum there is $(4,-14)$, with one through site.

**Method** (`six_frontier.py a b N`). This is the prefix grouping of [MIDDLECUT §2](MIDDLECUT.md#2-exhaustive-graphs), generalized to $N$ floors. Each group keeps, per potential, the least pair (score, partial tiling). This is sound because lexicographic order is translation invariant, and extending two prefixes by the same choices preserves the order of partial tilings.

* $c$ is not additive. For $c$ the sweep keeps one minimum per gap $g$ of $(D_g,E,-O)$, and $m_c$ is the least of them.
* Through sites need two dominoes of one column. For $b'$ a group keeps one minimum per set of even gaps already holding a vertical in the current column, and merges them when the column ends. $b'$ is stored as $(E,-O-\text{through})$.
* With `zsweep` the program sweeps along the height, with cross-section $a\times b$, and does not compute $b'$.

**Validation.**

* On 2×2×4, 2×3×4, 2×2×6, 3×3×4, 2×3×6 and 3×2×6 the sweep was compared with brute force from `landscape.tilings` and `landscape.moves`. Component ids (least tiling), sizes, every minimum with its least minimizer, and the trit edges were identical. On 2×3×6, 3×3×4 and 3×2×6 both sweep directions were compared.
* Every total equals `count.py`.
* The boxes 2×4×6, 3×4×6 and 2×4×10 are 2×6×4, 3×6×4 and 2×10×4 of MIDDLECUT stood on another side. Their component and edge counts (17/24, 157/232, 129/304) agree.

**Second program** (`six_check.py a b N [cap [procs]]`). For every component and potential not done it replays one certificate: a tiling $S$ of $X$, one trit, then flips to a tiling whose potential is below $m(X)$. The search is best-first over flips, seeded first with the trits out of the minimizers of $X$ and then with all trits. Every step is checked with `landscape.moves`, and the potential of the end tiling is recomputed with its own code. It enumerates every component up to the cap and recomputes $m$ there. Larger components start from the minimizers stored by the sweep and take $m$ from the sweep.

| Box | Components checked | Certificates | Unresolved | Not enumerated (cap) |
|---|---:|---:|---:|---|
| 2×3×6 | 6 | 16 | 0 | 0 |
| 2×4×6 | 16 | 48 | 0 | 0 |
| 2×3×8 | 16 | 42 | 0 | 0 |
| 3×3×6 | 8 | 32 | 0 | 0 |
| 3×4×6 | 134 | 464 | 0 | 0 |
| 3×3×8 | 16 | 40 | 0 | 0 |
| 2×5×6 | 32 | 112 | 0 | 4 (10^6) |
| 2×6×6 | 92 | 340 | 0 | 14 (10^6) |
| 2×3×10 | 28 | 68 | 0 | 4 (10^6) |
| 2×4×8 | 48 | 128 | 0 | 8 (3·10^5) |
| 2×3×12 | 54 | 118 | 0 | 16 (3·10^5) |
| 2×4×10 | 128 | 316 | 0 | 36 (3·10^5) |
| 3×3×10 | 88 | 312 | 0 | 0 (3·10^5) |
| 2×7×6 | 172 | 632 | 0 | 36 (3·10^5) |
| 2×5×8 | 132 | 436 | 0 | 28 (3·10^5) |
| **total** | | **3,104** | **0** | |

The sweep dumps are `six_out/six_*.jsonl`, the certificates `six_out/cert_*.jsonl` and the logs `six_out/run_*.txt` and `six_out/check_*.txt`.

## 3. Locality

**Outermost vertex.** The loop vertices are the sites of arcs and the through sites, each with its pair. The outermost site maximizes $3x+2y$. The *window at level $g$* is floors $g-2,\dots,g+1$ with every other domino frozen. Window flips are flips of the box, and window moves change $b$ exactly as they change the crossings at gap $g$ and the jewels of the two pairs.

`six_local.py a b N` takes, for each component not done for $b$, every minimizer (at most 50 per component; the least stored minimizer in components of more than $10^6$ tilings). For a rule choosing levels it runs one best-first search over (tiling, trit used) in each chosen window: flips, one trit, flips. The search succeeds when it reaches a potential below $m$ after the trit. Otherwise it exhausts the window; no final run was capped. Trits never change $E$ or $O$, so flips after the trit are always needed.

**Rules.**

* *Literal*: one pair at the outermost site (the highest), and the crossing level of the nearest end along its arc.
* *Site*: every pair at the outermost site, each with its nearest level.
* *R2*: as *site*, but distance along the loop counts horizontal steps only. The nearest end then brings the whole straight vertical run of through sites in its column, and every level of that run is allowed.
* *R3*: as R2, but only the far end of each run, where the loop turns horizontal again.

| Rule | Minimizers where every allowed window is exhausted without improvement |
|---|---|
| Literal | 129 (5 in 2×5×6, 10 in 2×6×6, 15 in 2×7×6, 99 in 2×5×8) |
| Site | 42 (2, 4, 6, 30) |
| **R2** | **0 of 3,900** |
| R3 | 24 (2×5×8) |

R2 is false in general: §6 gives tilings with no through site whose window at the nearest level has no move at all. The four boxes without a side of length two pass even the literal rule. So do 2×3×6, 2×4×6, 2×3×8, 2×4×8, 2×3×10, 2×3×12 and 2×4×10. At each of the 42 site-rule failures the site rule works when "outermost" is taken in another of the eight directions $(\pm3,\pm2),(\pm2,\pm3)$.

**The failures.** Every one of the 42 site-rule failures has a vertical run at the nearest end. The first, in 2×5×6, reads as follows. The floors are shown in pairs, $x$ across each pair, $y$ down. The symbols `><` and `v^` point to partners in $x$ and $y$, and `+` and `-` go up and down a floor.

~~~text
floors 0,1     2,3     4,5
       +v -+  +- -+  +- -v
       +^ -v  v+ +-  -v v^
       +v -^  ^v ><  v^ ^v
       +^ -v  +^ -+  ^- v^
       >< +^  -+ +-  -+ ^-
~~~

* The tiling has one crossing loop, with $E=6$, $O=10$ and two through sites.
* Its outermost site $(1,4)$ lies only on the pair-0 arc $(0,4)\to(1,4)\to\cdots\to(1,0)$. The nearest end, $(0,4)$, is one step away.
* Column $(0,4)$ crosses at gap 2 and again at gap 4, so the loop runs straight up through pair 1 into pair 2.
* In the window at level 2 the flip component of $T$ has 27 tilings. There are 64 trit targets and the flips after them reach 327 tilings. The best of these is $(6,-10)=m$.
* The window at level 4 reaches $(2,-18)$. Its improving trit uses cubes in floors 3 and 4 at $y=1,2$, where the pair-1 arc turns back up.

`six_verify_local.py` rebuilt these closures with `landscape.moves` and the potential code of `six_check.py` only. It confirmed the 2 cases of 2×5×6 (mirror images in height) and the 4 of 2×6×6 (`six_out/locality_cex_*.json`). In 2×6×6 the stuck window component has 360 tilings, with 908 trit targets and 4,641 tilings after them. The other 36 failures rest on `six_local.py` alone (`six_out/local_fail_*.json`).

**Which level of a run works** (`six_runs.py`, every run at an outermost site; one minimizer can have two).

| Runs | Near only | Far only | Near and far | None |
|---|---:|---:|---:|---:|
| 2 levels (2×5×6, 2×6×6, 2×7×6, 2×5×8, 3×3×8, 3×3×10) | 162 | 120 | 1,246 | 0 |

| Runs | Near + interior | Interior + far | All three | Any without the interior |
|---|---:|---:|---:|---:|
| 3 levels (2×5×8) | 112 | 96 | 226 | 0 |

In every run seen, one of the two levels nearest to the outermost site works.

**Horizontal distance.** Restrict the trit, and the flips before it, to cubes within Chebyshev distance $r$ of the outermost site. Flips after the trit either range over the whole window (A) or also stay within $r$ (B). The smallest $r$ that works at an R2 level, at the 2,988 minimizers of 3×3×6, 3×4×6, 2×5×6, 2×6×6, 2×7×6, 2×5×8, 3×3×8, 3×3×10 and 2×4×10 (`six_out/radius_*.txt`):

| | r = 1 | r = 2 | r = 3 |
|---|---:|---:|---:|
| A | 2,686 | 302 | 0 |
| B | 2,144 | 808 | 36 |

The first trit found by unrestricted best-first search is often far away, at Manhattan distance 4 or more for 235 of 588 minimizers in 2×7×6. Nearby trits exist anyway.

**With $b'$.** The failures and their shape are the same: 2, 4 and 6 site-rule failures in 2×5×6, 2×6×6 and 2×7×6, all with runs, and R2 works at all 558 $b'$-minimizers there.

## 4. SAT samples beyond exhaustive sizes

**Uncertified SAT sampling** (`six_stress.py a b N iso|loc count seed`). CaDiCaL proposes tilings with $E>0$ under one of two constraints: *iso*, no flip at all, so each component is a single tiling; *loc*, no flip lowers $b$ and at most 4 flips are available. Phases are randomized and each model is blocked within a run. Each component is enumerated (cap $10^5$). Every claimed improvement is a path replayed with `landscape.moves`. On 3×4×6, *iso* returned exactly the 10 flip-isolated not-done tilings known from the sweep. On 3×3×6 it returned none, which is also right.

| Box | Mode | Samples (runs) | Complete not-done comps | Minimizers | R2 tested | Radius 1/2/3/4 |
|---|---|---|---|---:|---:|---|
| 4×4×6 | iso | 64 (solver exhausted) | 64 | 64 | 64 | 64/0/0/0 |
| 4×4×6 | loc | 400 | 28 (+7 done) | 125 | – | – |
| 4×4×8 | iso | 1,496 (solver exhausted; two runs) | 1,496 | 1,496 | 1,496 | – |
| 4×6×6 | iso | 200; 3,000; 3,000; 1,500 | all | 7,700 | 4,500 | 1,226/263/11/0 |
| 4×6×6 | loc | 400; 300; 200 | 29; 18; 17 | 82; 62; 51 | 113 | 33/18/0/0 |
| 5×6×6 | iso | 1,500; 2,000; 1,000 | all | 4,500 | 3,000 | 763/223/14/0 |
| 6×6×6 | iso | 150; 3,000; 3,000; 1,500 | all | 7,650 | 4,500 | 1,141/333/25/1 |
| 6×6×6 | loc | 400; 300; 200 | 14; 14; 15 | 43; 39; 43 | 82 | 26/12/5/0 |
| 6×6×8 | iso | 1,500; 800 | all | 2,300 | 2,300 | 649/142/9/0 |

* Every complete not-done component had a replayed improving trit.
* At every minimizer, some pair at the outermost site works at its nearest level along the arc.
* At every minimizer where R2 was tested, it works.
* The radius is the smallest $r$ as in §3 (A), measured in the last run of each row.
* "Solver exhausted" means the solver ran out of models. Taken at face value, 4×4×6 has exactly 64 flip-isolated tilings with $E>0$ and 4×4×8 has exactly 1,496.
* Different seeds may repeat tilings. Most *loc* samples land in components of more than $10^5$ tilings and are skipped.

The logs are `six_out/stress_*.txt`. Exhaustive 4×4×6 was not reached in 20 minutes in either sweep direction.

## 5. Twist accounting

Write $d_z(p)$ for the step from site $p$ on floor $z$ to its partner (zero if the domino is vertical), and $w_z=(-1)^zd_z$.

**Column formula.** $4\,\mathrm{Tw}=-\sum_p\sum_{z<h}\det(w_z(p),w_h(p))$. This is the definition of Milet and Saldanha with $u=e_z$, as used in `landscape.py`, written column by column. `loops.py` checks it against `landscape.twist4` on every tiling of the five boxes of §1.

**Split by pairs.** Put $W_j(p)=d_{2j}(p)-d_{2j+1}(p)$. By bilinearity
$$
4\,\mathrm{Tw}=\sum_jS_j+\sum_{j<k}X_{jk},\qquad S_j=\sum_p\det(d_{2j}(p),d_{2j+1}(p)),\qquad X_{jk}=-\sum_p\det(W_j(p),W_k(p)).
$$
$S_j$ involves only pair $j$, and $X_{jk}$ only pairs $j$ and $k$. $W_j$ vanishes at jewels and through sites, so $X_{jk}$ splits further into terms $X(\gamma,\gamma')$ for curves $\gamma$ of pair $j$ and $\gamma'$ of pair $k$. `loops.py` checks the split on the same tilings.

**Lemma (winding identity).** Let $\gamma$ be a closed walk in $\mathbb Z^2$ by unit steps, and let $h$ be its winding number on unit faces. For a site $q$ put $w(q)$ = the mean of $h$ over the four faces at $q$. Let $\alpha=(q_0,\dots,q_r)$ be a walk by unit steps. Put $\Delta\alpha(q_i)=q_{i+1}-q_{i-1}$, with $q_{-1}:=q_0$ and $q_{r+1}:=q_r$. Let $\Delta\gamma(q)$ be the sum of next minus previous over the visits of $\gamma$ to $q$. Then
$$
\sum_i\det(\Delta\gamma(q_i),\Delta\alpha(q_i))=4\,(w(q_r)-w(q_0)).
$$

*Proof.* Take a step of $\alpha$ from $q$ to $q+v$. The four faces at $q+v$ minus the four at $q$ telescope into four differences across the lattice edges perpendicular to $v$ at $q$ and at $q+v$. Across an edge carrying a step $u$ of $\gamma$, the face on the $v$ side minus the face on the $-v$ side is $\det(u,v)$, because the face on the left of an arrow is one higher. Hence
$$
4\,(w(q+v)-w(q))=\sum\det(u,v)
$$
over the $\gamma$-steps $u$ incident to $q$ or $q+v$; steps parallel to $v$ contribute 0. Sum over the steps of $\alpha$. At each $q_i$ the steps of $\alpha$ are $v_{\rm in}$ and $v_{\rm out}$, the $\gamma$-steps at $q_i$ sum to $\Delta\gamma(q_i)$, and $v_{\rm in}+v_{\rm out}=\Delta\alpha(q_i)$. ∎

**Consequences for the slab curves.**

* Orient the curves so that at an even site a curve of pair $j$ leaves along its floor-$2j$ edge. Then $W_j(p)=(-1)^{x+y}\Delta_j(p)$ at every site of a curve, ends included, where $\Delta_j$ is next minus previous along the curve. The signs cancel in $\det(W_j(p),W_k(p))$.
* **Two closed curves.** A closed $\alpha$ telescopes to 0, so $X(\gamma,\gamma')=0$.
* **A closed curve against an arc.** $X(\gamma,\alpha)=-4\sigma\,(w_\gamma(\text{last vertex of }\alpha)-w_\gamma(\text{first vertex of }\alpha))$, where $\sigma=+1$ when $\gamma$ is in the lower pair and $-1$ otherwise.
* Closed slab curves are simple, so $h\in\{0,\pm1\}$. When both ends of the arc are off $\gamma$, $w\in\{0,\pm1\}$, so the term is $\pm4$ when $\gamma$ encloses exactly one end and 0 when it encloses both or neither.
* An end of an arc between pairs $k$ and $k+1$ cannot lie on a closed curve of pair $k$ or $k+1$, but it can lie on one of any other pair. This needs three or more pairs, so $N\ge6$. Then $w$ is $\pm\tfrac14$, $\pm\tfrac12$ or $\pm\tfrac34$ there, and the term is $\pm1$, $\pm2$ or $\pm3$. It already happens in 2×3×6: 6,752 of the 112,485 tilings have such terms, 6,928 equal to $+1$ and 6,928 equal to $-1$.

**The enclosure count.** Let $\mathrm{enc}$ be one quarter of the sum of the cross terms between closed curves and arcs. At a crossing between pairs $k$ and $k+1$ at site $p$, the site is the first vertex of one arc and the last vertex of the other. Which is which depends on the colour of $p$, and the two roles are always opposite. Summing the terms by ends gives
$$
\mathrm{enc}=-\sum_{\text{crossings }p\ (\text{pairs }k,k+1)}(-1)^{x+y}\big(Wd_k(p)+Wd_{k+1}(p)\big),
$$
where $Wd_k$ is the total of the functions $w_\gamma$ over the closed curves $\gamma$ of pair $k$. Contributions of non-adjacent pairs cancel.

**Balance.** Count colours on the two floors of pair $k$ inside a closed curve $\gamma$ of that pair. Interior sites are matched among themselves, crossed down, crossed up, or are jewels. So the colour-signed crossings inside $\gamma$ below the pair equal those above. Hence a closed curve in the bottom or top pair contributes nothing, $\mathrm{enc}\equiv0$ at height four, and each closed curve contributes an even amount.

**Checks** (`six_taskd.py`).

* The winding identity on 19,981 random polygon and walk pairs, 12,350 with an end on the curve.
* 19,980 closed–closed pairs, all 0.
* 360 SAT-built 6×6×6 tilings with a prescribed ring around a forced crossing, giving 34,228 cycle–arc terms, all equal to $-4\sigma\Delta w$. They include one end inside ($\pm4$: 380), both inside (0: 757) and ends on the curve ($\pm1,\pm2,\pm3$).
* The per-crossing formula on all 360 tilings.
* The balance on all 4,909 closed curves, with enclosed charges up to $\pm2$.

**The enclosure count is not a flip invariant.** `six_enc.py` stores two examples, each verified by the cross terms and by the per-crossing formula.

* `six_out/enc_flip.json`, 4×4×8: a vertical flip at gap 6, on cubes $(2,0,5),(2,0,6),(3,0,5),(3,0,6)$, takes $E$ from 4 to 6 and enc from 2 to 0.
* `six_out/enc_flip_keepE.json`, 6×6×6: a flip in floor 2, on cubes $(1,3,2),(1,4,2),(2,3,2),(2,4,2)$, keeps $E=12$ and takes enc from 0 to $-2$.

Its values in the data are as follows.

* It is 0 on every tiling of every not-done component of at most $10^5$ tilings in 3×3×6, 3×4×6, 3×3×8, 2×3×6, 2×4×6, 2×3×8, 2×5×6, 2×4×8 and 2×3×10. In all 15 boxes of §2 it is constant on every component small enough to enumerate, and no improving window trit found changed it.
* In the SAT samples of §4 (uncertified) it is nonzero at 16 of the 64 isolated tilings of 4×4×6, 160 of the 1,496 of 4×4×8, and 0.6–3 % of the isolated samples on the 6-wide bases, with values $\pm2,\pm4,\pm6$. At *loc* minimizers it was 0 except at 2 of 125 in 4×4×6.
* In random walks of flips and trits from samples with $\mathrm{enc}\ne0$, flips changed it in 3 of 4,999 steps on 4×4×8, 3 of 3,254 on 5×6×6 and 7 of 4,231 on 6×6×6, and in none of 3,053 on 4×6×6 and 4,001 on 6×6×8. Trits change it more often, for example 61 of 1,001 on 4×4×8.
* At the replayed improving trits with $E$ unchanged and $\mathrm{enc}\ne0$, $|\mathrm{enc}|$ went down 20 times, up 12 times and stayed the same 41 times.

## 6. The four-floor rule is false

**LP1′.** Let $R$ be floors 0–3 over an $a\times b$ base, with hole sets $H_0$ in floor 0 and $H_3$ in floor 3. Pair floors $(0,1)$ and $(2,3)$. For a tiling $T$ of $R$ minus the holes:

* $D$ counts the verticals from floor 1 to floor 2, and $O$ those inside the pairs;
* arcs of the slab curves end at middle crossings or at holes;
* a *through column* is a site with a middle crossing and a hole in the same column.

Let $v$ be the arc site or through column that maximizes $3x+2y$, then $x$, then the pair. Suppose

* $T$ minimizes $(D,-O)$ over its flip component in $R$, and
* an end of $v$'s arc nearest to $v$ (in steps along the arc) is a middle crossing whose column has no hole.

LP1′ asserts that then flips, one trit and flips inside $R$ reach a tiling with smaller $(D,-O)$. Applied to the window around the level of the outermost vertex of a $b$-minimizer, it would give $P_N$ for $b$ whenever the nearest end of that vertex is a plain crossing. Window moves change $b$ exactly as they change $(D,-O)$ of the window, and a $b$-minimizer minimizes $(D,-O)$ in each of its windows.

**Proposition 6.1.** LP1′ is false, and so is rule R2 of §3.

*Certificates.* `frozen_windows.py` contains two complete tilings, END of the 7×7×8 box and CORNER of the 8×8×8 box, and checks everything below with its own parser, move finder and loop tracer. Take the window around gap 4, floors 2–5. The verticals at gaps 2 and 6 give its holes.

| Quantity | END | CORNER |
|---|---|---|
| Verticals at gaps 1 to 7 | 11, 12, 5, 2, 7, 14, 11 | 10, 10, 4, 2, 4, 14, 10 |
| Global $(E,-O)$ | $(28,-34)$ | $(26,-28)$ |
| Window $(D,-O)$ | $(2,-12)$ | $(2,-8)$ |
| Arcs per pair | 6, 7, 8, 7 | 5, 6, 8, 7 |
| Through sites, closed slab curves | 0, 0 | 0, 0 |
| Flips in the whole box | 0 | 0 |
| Trits at gaps 1 to 7 | 9, 10, 0, 0, 0, 13, 7 | 11, 12, 0, 0, 0, 16, 10 |

*Proof.*

1. Neither box has a flip, so each tiling is a whole flip component by itself, globally and in the window. This proves both minimality hypotheses and leaves no other minimizer to choose.
2. The outermost vertex is the top right corner of the base, which strictly maximizes $3x+2y$. In END it is $(6,6)$, which carries the gap-4 crossing and lies on one arc of pair 1 and one of pair 2. In both pairs its nearest end is the crossing itself, at distance zero, and the column has verticals only at gaps 1, 4 and 7, so no hole. In CORNER it is $(7,7)$, which lies only on an arc of pair 2. That arc runs from the gap-4 crossing $(7,6)$ to the hole $(0,7)$ at gap 6, at distances 1 and 7. The column of $(7,6)$ has no hole. So the hypothesis of LP1′ holds.
3. A move in the window uses only floors 2–5, so a trit there is at gap 3, 4 or 5. There is none, and there is no flip. So the window has no first move at all, even allowing several trits, which contradicts LP1′.
4. There is no through site, so R2 allows only gap 4, even if every pair at the outermost site is tried. This contradicts R2. ∎

Both tilings still descend. In each, one trit at gap 2 or at gap 6, followed by one flip of the new vertical with a neighbouring one, lowers $E$ by two at fixed $O$. `frozen_windows.py` replays all four moves. In END the two trits start at the far ends of the two arcs through the outermost vertex.

**Small boxes** (`six_window.py a b N`). Every tiling of every not-done component of the boxes below was cut at every level (components up to $3\cdot10^5$ tilings; 4 components of 2×5×6 skipped). In each window component every window minimizer was classified by the nearest end of $v$: *mid*, a middle crossing with no hole; *tie*, two ends at equal distance of different kinds; *through*, $v$ or its nearest end is a through column; and *hole*.

| Box | Window minimizers | mid | tie | LP1′ fails | through: improves / stuck |
|---|---:|---:|---:|---:|---|
| 2×3×6 | 1,088 | 710 | 58 | 0 | 174 / 0 |
| 3×3×6 | 1,024 | 260 | 0 | 0 | 368 / 0 |
| 2×4×6 | 15,080 | 7,962 | 860 | 0 | 2,603 / 0 |
| 2×3×8 | 104,366 | 57,456 | 6,526 | 0 | 19,628 / 0 |
| 2×5×6 | 33,980 | 18,020 | 1,040 | 0 | 5,882 / **8** |
| 3×4×6 | 21,996 | 9,596 | 463 | 0 | 6,798 / 0 |
| 3×3×8 | 91,488 | 15,440 | 2,432 | 0 | 24,082 / 0 |

A tie of a hole with a through column has no plain end, so it does not meet the hypothesis. This applies to 634 of the ties of 2×3×8 and to all 2,432 of 3×3×8. The other 117,757 *mid* and *tie* windows meet the hypothesis, and all of them improved. The 8 stuck windows (`six_out/lp1_fail_2x5x6.json`) are the windows of §3 and lie outside the hypothesis. Such a window is not optimal for its holes: the best tiling of the 2×5×4 window with these holes has $(4,-14)<(6,-10)$, but no single trit reaches it. So LP1′ holds on every window cut from these boxes, and the first failures found are in the 7×7×8 and 8×8×8 boxes.

**Proposition 6.2 (no fixed radius without holes).** For every integer $r\ge1$ there is a tiling of a $(4r+5)\times(4r+4)\times4$ box with a single crossing loop and exactly two middle crossings, in which the whole square of Chebyshev radius $r$ about the outermost loop vertex lies in the box and supports no flip or trit.

*Construction.* Put $k=2r+1$, $a=k+2$, $b=k+1$, and use the sites of $[-a,k]\times[-b,k]$. Put the middle crossings at $p=(0,0)$ and $q=(-a,-b)$. Draw directed curves separately in each pair.

* In pair 0 go from $p$ south to $(0,-b)$ and west to $q$.
* In pair 1 go from $q$ north to $(-a,0)$ and east to $p$.

In each pair use four disjoint $k\times k$ squares. The table gives the corner nearest $p$ and the signs of the two coordinate directions extending from it. For example, a corner $(s,t)$ with signs $(-,+)$ means the sites $(s-i,t+j)$ for $0\le i,j<k$.

| Signs | Pair 0 | Pair 1 |
|---|---|---|
| (+,+) | (0,1) | (0,1) |
| (+,−) | (1,0) | (1,0) |
| (−,+) | (−1,0) | (−1,1) |
| (−,−) | (−1,−1) | (0,−1) |

In each square draw all $r$ concentric perimeter cycles, of side lengths $k,k-2,\dots,3$ in sites. At the corner nearest $p$, each cycle comes in horizontally and leaves vertically. All sites of the pair off these curves and the path get in-pair verticals, including the centre of each square. For every arrow put a domino over its edge, on the lower floor of the pair if its tail has even $x+y$ and on the upper floor otherwise.

*Proof.* The squares of each pair miss its path. A cycle vertex or an internal path vertex has one arrow in and one out, with tails of opposite parities, so both floors are covered once. Since $p$ is even and $q$ odd, the path edges at both ends occupy floor 0 in pair 0 and floor 3 in pair 1, and the middle crossings fill exactly the remaining cells. The two paths form a single crossing loop. All its sites other than $p$ have nonpositive coordinates with at least one negative, so $p$ is the outermost vertex.

Inside $B=[-r,r]^2$ the squares leave only the south ray of pair 0 and the west ray of pair 1 to the paths, and all centres lie outside $B$. In local coordinates $i,j$ of a square, the sites in $B$ have $i,j\le r$, and on a perimeter of depth $h<r$ the far sides have coordinate $2r-h>r$. Hence every horizontal arrow inside $B$ points toward the $y$-axis, and every vertical arrow in the base points away from the $x$-axis, the two rays included.

* Arrows on opposite parallel edges of a unit square have the same direction, hence tails of opposite parities, so they are not on the same floor. This excludes flips in horizontal planes.
* The same projected edge in two pairs would have the same direction in both, hence floors of the same parity, and no edge is doubled within a pair. The only vertical domino in $B$ is at $p$. This excludes flips in vertical planes.
* A trit must use the vertical at $p$ and two perpendicular dominoes on floors 1 and 2 at a site diagonal to $p$. From the corners above, the directions from that site to its partners on floors 1 and 2 are west and east at $(-1,-1)$, south and north at $(-1,1)$, north and south at $(1,-1)$, and east and west at $(1,1)$. They are parallel in every case. ∎

`frozen_windows.py` builds these boxes for $r=1,\dots,6$ and checks coverage, the loop, the outermost vertex and the absence of moves in the square. The tilings have flips farther away, and they make no claim of minimality. With two middle crossings they are covered by [TWOCROSSINGS](TWOCROSSINGS.md): their flip components do reach a split tiling.

**Consequences.**

* *Without holes.* Every arc end is a middle crossing and there is no through column, so the hypothesis always holds. LP1′ for hole-free $R$ is therefore the one-trit conjecture of MIDDLECUT with the sign $-O$, which stays open. By Proposition 6.2, a proof of it cannot rely on the neighbourhood of the outermost vertex alone. It must use minimality over the whole flip component.
* *At every height.* In Proposition 6.1 the tilings are whole flip components, their window at the level of the outermost vertex is completely frozen, and the windows two floors lower and higher improve. So a proof of $P_N$ cannot work in the four floors around the level of the outermost vertex. It has to use other levels.

## 7. Status

The hand proofs of §5 have no outside review or formal verification. The exhaustive tables are finite computations by two programs that share only `landscape.py`. Of the 42 locality failures, 6 were confirmed by the second program and 36 rest on `six_local.py`. $b'$ was not checked on the 52 large components named in §2. All of §4 is uncertified evidence. The certificates of §6 are checked by `frozen_windows.py`, which shares no code with the other programs. LP1′ is false. Its hole-free case and the extension of $P_N$ to every height are open.

## Programs

| Script | Purpose |
|---|---|
| `loops.py L M N` | Column formula, split by pairs, closed-curve vanishing and loop structure on every tiling. |
| `six_frontier.py a b N [brute] [dump] [zsweep]` | Flip components, minima of $b,b',c,a$ with least minimizers, trit edges. |
| `six_check.py a b N [cap [procs]]` | Second program: replays a certificate for every component not done. |
| `six_loops.py` | Slab curves, through sites, crossing loops, cross terms, enclosure count, rules R2 and R3. |
| `six_local.py a b N [b2] [horizontal]` | Windows at the outermost site of every minimizer, and the horizontal radius. |
| `six_runs.py`, `six_verify_local.py` | Which levels of a vertical run work. Independent exhaustive check of the locality failures. |
| `six_window.py a b N` | The test of LP1′ on windows cut from the six- to eight-floor data. |
| `frozen_windows.py` | Standard library only. The counterexamples of Proposition 6.1, their escape moves, and the construction of Proposition 6.2 for $r\le6$. |
| `six_stress.py a b N iso\|loc count seed` | Uncertified SAT samples. |
| `six_taskd.py`, `six_enc.py`, `six_show.py` | Checks of §5, flips changing the enclosure count, printing tilings. |
