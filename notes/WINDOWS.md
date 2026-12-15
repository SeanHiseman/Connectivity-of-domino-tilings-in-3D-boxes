# Independent boundary holes do not guarantee a reachable cut

## Abstract

A two-floor rectangular window can have independent top holes, a tileable top remainder, and a tiling from which no move is possible. We give a hand-checkable example over $7\times8$ and extend it to $7a\times8b$ for all positive integers $a,b$. A smaller example over $6\times7$ has a trapped component of size six. Attaching the missing floor unlocks both examples. Separately, a $12\times14\times3$ full box admits a tiling from which every initial flip or trit increases the number of vertical dominoes. A verified path nevertheless reaches a cut. These are obstructions to two proposed proof strategies for PC-4168. The connectivity question for arbitrary full boxes remains open.

## 1. Setting

Write $D=[w]\times[l]$ with coordinates starting at zero. In $W_h(S)$ remove $S\subseteq D$ from the top floor of the $h$-floor box. A horizontal cut is an internal floor interface crossed by no domino. A component is **trapped** if no member has a horizontal cut. A set is independent if no two of its sites share an edge.

The [minimum-volume reduction](../notes/PC4168.md#32-a-necessary-condition-involving-both-sides-of-an-interface) explains why independent holes matter. In a component of a full box with no reachable cut, minimize the total number of dominoes parallel to a chosen axis. Each interface must then have independent crossings. Two adjacent crossings decrease that total by a flip. Removing the outer floor leaves a window whose holes are independent, with a tileable complement witnessed by the discarded floor.

The **restricted cut lemma** would say that under these two conditions every component of a tileable window of height at least two reaches a cut. We disprove it even when there is a unique tiling of the top remainder.

For the diagrams below each column of symbols is a floor shown in plan view. Coordinates increase rightward and downward. Arrows point to a horizontal partner. Matching stars in the first two floors denote vertical dominoes. A hash denotes a hole. The third diagram gives a planar matching of $D\setminus S$, called a cap. To form a full three-floor box, attach this cap and pair corresponding hashes between the second and third floors. Number sites by $i=x+wy$ and use $i+wlz$ for the cells of the full box.

## 2. A frozen window of height two

**Theorem 1.** For every positive $a,b$ there is an independent set $S$ in a $7a\times8b$ rectangle such that $D\setminus S$ is tileable and $W_2(S)$ has both a frozen tiling without a cut and a tiling with a cut.

**Proof.** Start with the following $7\times8$ block.

~~~text
bottom   top      cap
v><><><  #v#v><v  #v#><><
^v><><v  v^v^v#^  v^><v#v
v^v><v^  ^v^#^><  ^><#^v^
^v^*v^v  v^#*><#  ><#><^#
v^><^v^  ^><#v#v  v><#v#v
^><><^v  v#><^v^  ^#><^v^
><><><^  ^><><^v  v><><^v
*><><><  *#><><^  ^#><><^
~~~

The holes are $0,2,12,17,23,27,31,33,36,50$, an independent set. The arrows pair up, and the two stars are at sites 24 and 49. Use the cap matching on the top remainder and pair consecutive rows in the intact bottom rectangle to obtain a cut tiling.

To check that the displayed window is frozen, scan the two arrow diagrams. Neither has horizontally adjacent vertical arrow pairs nor vertically adjacent horizontal arrow pairs. No horizontal pair appears in both floors, and the stars are nonadjacent. This excludes flips.

A trit requires a star and a projected unit square containing it. The diagonally opposite site must be paired inside that square on both floors. The table lists every possibility. In each case the top partner lies outside the square.

| Star | Opposite | Other two corners | Top partner of opposite |
|---:|---:|---|---:|
| 24 | 16 | 17, 23 | 9 |
| 24 | 18 | 17, 25 | 11 |
| 24 | 30 | 23, 31 | 29 |
| 24 | 32 | 25, 31 | 39 |
| 49 | 43 | 42, 50 | 44 |

Place $a$ copies side by side, then stack $b$ such bands, reflecting alternate bands left to right. Use the same reflections for the caps. No trit straddles a seam, since that would require a domino crossing it. A new flip would require two parallel, aligned dominoes immediately on the two sides. The following table gives starting coordinates along each seam for arrows parallel to it. The first pair of rows compares the right and left edges of consecutive blocks. The second pair compares the last row of a band with the first row of a reflected one. Reflections of a whole comparison preserve disjointness.

| Seam | Floor | First side | Second side |
|---|---|---|---|
| Between columns | Bottom | 1, 3, 5 | 0, 2, 4 |
| Between columns | Top | 0, 4, 6 | 1, 3, 5 |
| Between rows | Bottom | 1, 3, 5 | 0, 2, 4 |
| Between rows | Top | 2, 4 | 1 |

Stars on the seams occur only on one of the two sides in each comparison. Hole positions across a column seam are 3 versus 0, and across a row seam are 1 versus 4 and 6. Thus the holes remain independent and the tiled window stays frozen. The cap and a cut tiling extend block by block. $\square$

In particular, taking $a=8k$ and $b=7k$ gives arbitrarily large square bases.

## 3. A six-element component and two explicit escapes

Here is the $6\times7$ example in the same notation.

~~~text
bottom  top     cap
><><><  v#v><#  v#><v#
v><><v  ^v^v><  ^><v^v
^v><v^  v^#^#v  ><#^#^
v^*v^v  ^#*><^  v#><><
^><^v^  ><#v#v  ^v#v#v
v*><^v  #*v^v^  #^v^v^
^><><^  ><^#^#  ><^#^#
~~~

Its independent holes are $1,5,14,16,19,26,28,30,39,41$. The cap and any full bottom matching again give a cut. Direct traversal from the displayed window finds the following complete component.

| Crossings in the window | Tilings |
|---|---:|
| 20, 31 | 1 |
| 20, 36 | 2 |
| 20, 38 | 2 |
| 20, 36, 37, 38 | 1 |

Every member retains site 20. The traversal in [witnesses.py](../code/cuts/witnesses.py) uses the original repository's independent local rematching code to test every connected group of two or three dominoes. It includes alternating six-cycles with chords, which are compositions of two flips. See [the proof of move equivalence](../notes/PC4168.md#5-independent-verification-by-assigning-black-vertices).

**What changes on attaching the caps?** Each single block has only one possible cap, as verified by enumerating planar matchings. On $6\times7$, a trit shifts the upper interface crossing from 19 to 24, a second trit shifts the lower crossing from 20 to 25, and a flip removes the pair at 25 and 31. This reaches a cut. Any other member can first return to the displayed one within the window.

On $7\times8$, a trit shifts the upper crossing from 17 to 9. Eleven more moves confined to the lower two floors produce a cut. All cycles for both paths are listed and replayed in [witnesses.py](../code/cuts/witnesses.py). In the repeated construction of Theorem 1 use the displayed caps, then transport this path independently to each block by its reflection and translation. This produces a common cut after $12ab$ moves.

For each of these first trits the new upper crossing set contains an adjacent pair, respectively 24 and 30 or 9 and 2. Thus the attached tiling already fails the necessary condition that independence persist after every trit in a minimum-vertical representative.

Two independent calculations give the following complete window graphs by component size. The mask is $\sum_{i\in S}2^i$. Each second row uses the boundary immediately after the first trit while the cap is held fixed thereafter.

| Base | Boundary mask | Trapped component | Component reaching a cut |
|---|---:|---:|---:|
| 6 by 7 | 2750188961826 | 6 | 68,898,424 |
| 6 by 7 | 2750205214754 | none | 156,827,386 |
| 7 by 8 | 1125979506479109 | 1 | 110,585,477,059 |
| 7 by 8 | 1125979506348549 | none | 402,867,607,851 |

## 4. What the smaller searches show

A repeated unresolved boundary is a hole set represented among trapped components at a later height than its first tileable occurrence. By [Lemma 4](../notes/PC4168.md#31-which-failures-come-from-geometry), these are exactly the boundaries with both a cut tiling and a trapped component at that later height.

**Classification over $4\times5$.** All 100 repetitions occur at height two. They form 25 orbits of four under rectangle reflections. Each boundary has exactly one trapped component.

| Size | Boundaries | Reflection orbits |
|---:|---:|---:|
| 1 | 76 | 19 |
| 2 | 20 | 5 |
| 6 | 4 | 1 |

Normalize by putting the absent outer column at $x=0$ and requiring sites $1,5,9,13$ present on top. Every member of every normalized trapped component has verticals at 1 and 13 and the upper pair $(5,9)$. All have a representative with exactly these two verticals and the same bottom matching

$$
(0,4),(2,3),(5,6),(7,11),(8,9),(10,14),(12,16),(15,19),(17,18).
$$

The [full table](../code/cuts/exceptions45.tsv) gives a minimum-vertical representative and an escape matching for each orbit. In every case both $S$ and $D\setminus S$ are tileable. Attach the unique cap on $D\setminus S$. For each edge of the escape matching of $S$, flip the two corresponding vertical connectors between the top and the cap. These flips are disjoint and produce a cut immediately below the cap. This proof works for every member of the trapped component.

**Targeted scan.** For each listed base we tested all independent $S$ with tileable $D\setminus S$ at the stated heights. Every tested window was connected.

| Base | Boundaries | Symmetry orbits | Heights |
|---|---:|---:|---|
| 3 by 8 | 1,624 | 440 | 2, 3 |
| 4 by 6 | 1,793 | 466 | 2, 3 |
| 5 by 5 | 2,633 | 352 | 3 |

On $5\times5$, $|S|$ must be odd, so a height-two window has odd volume. The table makes no assertion about untested heights or minimality of the counterexamples.

## 5. A full box requiring an initial increase

**Proposition 2.** There is a $12\times14\times3$ box tiling with no planar cut for which every possible first flip or trit adds two vertical dominoes. This tiling can reach a cut.

**Certificate.** [barrier.txt](../code/cuts/barrier.txt) gives the three floors in parallel columns with the same arrow convention. A plus points one floor up and a minus points one floor down. There are 48 vertical dominoes and no cut perpendicular to any axis. The only 54 elementary moves are flips of two aligned horizontal dominoes on the upper two floors into two verticals. In particular its lower two floors, with the outgoing sites removed, form another frozen window with independent holes. A sequence of 123 elementary moves in [barrier-path.txt](../code/cuts/barrier-path.txt) reaches a cut above the bottom floor. Each line lists a cycle in order, with indices $x+12y+168z$. [barrier.py](../code/cuts/barrier.py) checks the initial move set both by rematching small groups and by following alternating paths. It then checks and switches every cycle in the certificate. $\square$

This excludes a strategy that demands a nonincreasing vertical count at every elementary step along this chosen axis. A chorded six-cycle can abbreviate two flips with an intermediate increase, so the distinction between a single move and equality of generated components matters here.

## 6. Verification

From `code/cuts` the following checks use only Python's standard library. Keep assertions enabled.

~~~powershell
python -B witnesses.py
python -B barrier.py
~~~

For the exhaustive tables run

~~~powershell
New-Item -ItemType Directory -Force engine/target | Out-Null
rustc -O -C overflow-checks=yes layers.rs -o engine/target/layers.exe
rustc -O -C overflow-checks=yes checker.rs -o engine/target/checker.exe
python -B audit.py
~~~

The two Rust programs share no code. Their underlying component algorithms are proved in [Sections 4 and 5 of the original note](../notes/PC4168.md#4-computing-components-by-floors). The following changes apply.

* In fixed-boundary mode [layers.rs](../code/cuts/layers.rs) sweeps along $y$, with a sheet of dimensions $w\times h$. Omit prescribed holes from both matching enumeration and edits. Any prefix crossing into a missing site has no continuation. Preserve every component, including those without outgoing crossings, and require an empty outgoing boundary at the end. The product and interface move proof is unchanged.
* [checker.rs](../code/cuts/checker.rs) deletes the prescribed sites, orders black vertices by $(y,x,z)$ and retains all classes. Track possible horizontal cuts as bits. Initially every bit is set. Assigning a vertical edge clears the corresponding bit in the child. Union bits when classes merge, since existence of a representative realizing each cut suffices. A final zero mask certifies a trapped component.
* [boundaries.py](../code/cuts/boundaries.py) generates independent subsets and tests the complement by planar matching recursion. [audit.py](../code/cuts/audit.py) independently enumerates maximal matchings, whose unmatched sites are precisely the eligible sets. It compares the expanded orbits with that second list, then checks agreement on all component sizes.
* In repeat mode both algorithms record the hole sets at each height and report a component only if its set appeared at an earlier height. The audit compares both complete reports with all reflections of the tabulated representatives. It also checks closure from each representative using independent local rematching, verifies the fixed pairs and checks the escape matchings.

To regenerate the representative table by direct enumeration on the exceptional regions, run

~~~powershell
.\engine\target\checker.exe 4 5 5 --repeats | Set-Content -Encoding ascii engine/target/repeats.txt
python -B exceptions.py 4 5 engine/target/repeats.txt | Set-Content -Encoding ascii engine/target/regenerated.tsv
Compare-Object (Get-Content exceptions45.tsv) (Get-Content engine/target/regenerated.tsv)
~~~
