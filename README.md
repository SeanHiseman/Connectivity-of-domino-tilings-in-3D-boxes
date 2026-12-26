# Connectivity of domino tilings in three-dimensional boxes

A domino covers two face-adjacent cells. A flip switches two dominoes in a square. A trit switches three mutually perpendicular dominoes in a unit grid cube. Do these moves connect all tilings of every rectangular box of even volume?

**Yes: every even-volume box is connected.** The proof is short and by hand. It is written up in [paper/every-box/every-box.pdf](paper/every-box/every-box.pdf) (10 pages) and in a [note](notes/EVERYBOX.md). The theorem is also [proved in Lean 4](code/lean/README.md), with no `sorry` and only the standard axioms. [One file](submission/Solution.lean) proves the official statement of [Physics Commons problem PC-4168](https://openrsi.foundation/openrsi-physics/#commons/p/PC-4168). No mathematician has reviewed it yet.

The other results came earlier. They prove special cases in other ways, show where local methods fail, and give necessary conditions for a counterexample. Several of them reduce the general theorem to conjectures. The theorem no longer depends on these conjectures, and they stay open as statements of their own.

## The theorem

* [**Every box of even volume is connected by flips and trits**](notes/EVERYBOX.md). In two neighbouring floors the dominoes define a conserved flow on the grid vertices. Its lines run between vertical dominoes, holes and box corners. A line from a black to a white vertical domino can be carried out by flips and trits and removes both. If there is no such line, the vertical dominoes are bounded by the holes, and comparing neighbouring pairs of floors leaves none.
  * Any two tilings of an a×b×N box with ab even are joined by O((ab)²N) moves.
  * A full check of Lemmas 1, 4 and 5 and their consequences on five small bases, 5.8 million slabs, finds no failure. It does not test Lemmas 2 and 3 directly. A separate program finds no failure of Lemma 2 on 291,555 closed curves in random slabs (`check_parity.py` in `paper/every-box`). The proof also runs as an algorithm. It brings a 98×98×112 tiling with 291,118 vertical dominoes to none, with every move checked. Run `python flow.py frozen` and `node flow_check.js 2 4` in `code/flow`.

## Connectivity and cuts

Every even-volume box with a side of length three or four has a separate proof. For three it is written up in [paper/connectivity-3xMxN.pdf](paper/connectivity-3xMxN.pdf). For four it is [computer-assisted](notes/WIDTH4.md).

* [Cuts in domino tilings of three-dimensional boxes](notes/PC4168.md) proves connectivity for every even-volume box with two side lengths equal to one of $(3,3),(3,4),(4,4),(3,5),(3,6),(4,5),(3,7)$. The third side is unrestricted. No single window height works for every rectangular base.
* [One good height is enough](notes/GOODHEIGHT.md). For a base a×b, remove any balanced set of top cells from the a×b×n box. If for one height n all these regions can be tiled and are connected, then a×b×N is connected for every N ≥ n of even volume. The proof is short and by hand.
  * Exact computation then gives two new families: **4×6×N for every N**, and **5×5×N for every even N**. Two separate programs agree.
  * Conjecture H: the height ⌊(a+b−1)/2⌋ + 1 is always good. It would imply connectivity of every even-volume box. It holds on all bases computed and is open in general.
  * If at one height every tiling can be moved until its top floor has only vertical dominoes, the same holds at all greater heights. Over a base of even area with both sides at least 3, all sufficiently tall boxes are then connected. This uses a theorem of Saldanha.
  * A checked 7×7×3 example refutes a natural shortcut. Run `python isolated.py` in `code/height`.
* [Compression alone is enough](notes/COMPRESSION.md). **Every even-volume box whose two shortest sides are at most 6 is connected**, and so is 4×7×N for every N. New among these are 4×7×N, 5×6×N and 6×6×N.
  * Suppose that over each base a×b with a ≤ b, at one height n ≤ b, every tiling can be moved until its top floor has only vertical dominoes, whatever top cells are missing. Then every even-volume box is connected. The proof is short and by hand. The hypothesis is open for general bases.
  * A computer-assisted proof gives the hypothesis on 4×4, 4×5, 4×6, 4×7, 5×5, 5×6 and 6×6. Two sets of programs agree. Run `python check_formula.py patterns/6x6x6.txt 0/1 cadical195 4,7,6` in `code/compression` for one base.
  * A hand proof gives it on every 2×b base, with six local rules that count the dominoes along the long side first.
  * [Every 3×b base](notes/WIDTH3.md) has a hand proof too, with twelve rules. No horizontal domino above floor ⌊(b+3)/2⌋ is ever needed. Run `python width3_windows.py` in `code/width` for a separate test.
* [**Every even-volume box with a side of length four is connected.**](notes/WIDTH4.md) A computer-assisted induction gives the hypothesis of [COMPRESSION](notes/COMPRESSION.md) on 4×b for all b ≥ 8 at once, with 63 statements about at most five dominoes. Run `python width4_check.py rules` and `python width4_check.py windows` in `code/width`.
* [**5×7×N, 5×8×N and 5×9×N are connected for every even N**](notes/WIDTH5.md), and so is 6×7×8. The proof uses a cost that pushes every exchange the same way at every place of the box, and a cut at the highest horizontal domino. Checked refutations do the rest. Run `python width5_check.py boxes 5 7 8` in `code/width`.
* [The height from which every top pattern can be tiled](notes/TILEABLE.md). Remove any balanced set of top cells from an a×b×n box with a ≤ b. The rest can always be tiled if n ≥ ⌊(a+b−1)/2⌋, and not always one floor lower. The proof is by hand, with disjoint paths and an isoperimetric inequality.
* [How high a tiling with no moves can be](notes/NOMOVES.md). If a tiling of an a×b×n box with some top cells missing, a ≤ b, has no flip and no trit, then n ≤ ⌈b/2⌉. The proof is by hand and counts dominoes in unit cubes with explicit weights.
* [The 4×6×6 box is connected](notes/BOX466.md), the smallest box not covered by a side of length three or by the families of the first note. It is now also covered by [GOODHEIGHT](notes/GOODHEIGHT.md). A computer-assisted proof shows that every tiling of 6×6×4 with a vertical domino across the middle plane has flips and trits that lower the measure $(E,-O)$ of [LOOPS](notes/LOOPS.md). Run `python pat_check3.py` in `code/twist`. It justifies every clause of the formula from its meaning, including a fresh search for an improving sequence inside each excluded pattern. Two further checkers agree.
* [4×6×N is connected for every even N](notes/EXCESS.md). Every box of even height reduces to a window lemma on four floors over its base, with holes in the outer floors, at a level chosen by an excess count. If the lemma holds on every base, every even-volume box is connected. Certificates prove the lemma on the 4×6 base and six smaller bases. Run `python win_check.py 2x3 2x4 2x5 3x3 4x4 4x5 4x6` in `code/excess`. A second checker, `win_check3.py`, agrees. Both justify every clause from its meaning.
* [Sealed sets in stuck windows](notes/GROWTH.md) studies that window lemma on other bases.
  * A four-stage local rule proves it on five small bases but fails at 22 windows on 3×4, 4 up to symmetry. The lemma still holds there.
  * When the search for a cancellation fails, the sets it reached can be made larger, or in-slab verticals gained, in at most two moves besides planar flips. This holds at every window of positive excess on six bases up to 2×6 and 3×4, by exhaustion.
  * Hand proofs describe the dominoes that leave these sets and five ways to enlarge them. Examples show that no bound of up to five moves works on all bases when planar flips are counted.
  * Conjecture G states the general version. It would imply connectivity of every even-volume box, and it is open. Run `python check.py rule` in `code/growth` to check the 3×4 failures.
* [Two crossings](notes/SLAB.md) proves by hand the first case of that window lemma on **every rectangular base**: two middle crossings. The two pairs of floors can be prepared separately. Windows with four or more crossings remain open. Run `python slab_check.py` in `code/slab` to test the steps of the proof.
* [Independent boundary holes](notes/WINDOWS.md) gives frozen windows, explicit escapes after attaching a floor, and a box tiling where reaching a cut requires an initial increase in the vertical domino count.
* [Sparse interior floors](notes/MIDDLE.md) proves connectivity to a parallel tiling in height three with at most six horizontal dominoes on the middle floor. It also proves cut criteria for arbitrarily many separated groups in taller boxes.

## Results for unbounded dimensions

* [End-floor reachability](notes/AXIS.md) classifies the components under flips in planes containing one chosen axis and gives a matching criterion for reaching an end cut.
* [Spanning chains](notes/CHAINS.md) gives an invariant for flips in one direction and a minimum cut algorithm for optimizing the number of chains by rearranging one floor.
* [Two floors with missing boundary cells](notes/BOUNDARY.md) proves connectivity for arbitrary omissions along one side, with at most one missing cell at each site. It also gives a criterion for cutting off a side face in a box of arbitrary even height.
* [Interior bands](notes/STRIPS.md) proves that a band of $4w+2h+2$ consecutive rows in a $w\times l\times 2h$ box gives a reachable cut if no domino in the band crosses between different pairs of floors. It also proves connectivity for two floors with missing cells on opposite ends when the length is at least twice the width, with at most one missing cell per site. [The flow bound](notes/STRIPS.md#6-a-bound-in-terms-of-the-signed-flow) shows why the required length can grow linearly with height when the exterior is fixed.
* [Alternating cycles](notes/CYCLES.md) reduces connectivity to a condition on families of disjoint chordless cycles with a freely chosen complementary tiling. The condition holds for families on at most seventeen sites in every box.
* [A height function for boxes with a side of length three](notes/HEIGHT3.md) proves connectivity for **every even-volume $3\times M\times N$ box**. The alternating sum of the three floor heights can always be moved toward one straight planar target. The [proof](notes/HEIGHT3.md#the-straight-target-in-every-rectangle) reduces all sizes to four windows of $14\times14$ sites. Run `python straight_window.py` in `code/height3` to check the four certificates. The stronger witness-pair conjecture for arbitrary planar targets [fails even in cut-free classes](notes/HEIGHT3.md#a-counterexample-to-conjecture-13) on every even-area base with both sides at least ten. The 2025 survey of Klivans and Saldanha lists connectivity of boxes as open, and we know of no earlier result for a side of length three. See [references](references/README.md) for related work.
* [Peeling a box in diagonal layers](notes/LAYERS.md) reduces connectivity of every even-volume box to a statement about one diagonal layer, the Layer Claim. **The Layer Claim is false**, and so is its weakening that allows one moving exterior domino. This induction cannot prove the general theorem. The note also describes when a flip is blocked and shows that the same induction with one cell at a time fails in the $8\times8\times8$ box. Follow-up notes:
  * [Peeling from one corner](notes/STAIRS.md) reduces to whole layers and records the failed Link Claim and earlier tests.
  * [One path in a free layer](notes/PATHS.md) refutes the Exchange Claim at t = 24, extends the pair to complete boxes (at most 456 moves) and checks the reductions.
  * [Two strips and one exterior domino](notes/TWOSTRIPS.md) gives a 744-cell counterexample at t = 15 and a family of them.
  * [Reducing lower matchings to rows](notes/ROWS.md) proves the matching test for that family through t = 80.
  * [Which cells of a layer tile with everything above](notes/COUNTING.md) shows the planned Counting Lemma is false as stated and proves one step.
  * [The weaker hypothesis G is false](notes/SIDE.md) gives a certified counterexample at t = 22 in the $24\times24\times24$ box.
* [Midpoint conflicts](notes/MIDPOINT.md) characterizes the obstruction from winding at fixed common holes and gives a cut with a single common hole. In every $3\times M\times 2h$ box with $h\ge2$, each component has a minimum-conflict representative whose projection has only paths, monotone along the strip after removing their endpoints.

## The twist landscape

* [The twist landscape and a funnel conjecture](notes/TWIST.md) tests a route through the Milet–Saldanha twist. Flips keep the twist and each trit changes it by ±1.
  * Climbing to the extreme twist fails.
  * The **Funnel Conjecture**: in every box, each flip component of positive twist contains a tiling with a twist-lowering trit. Together with joining the twist-zero components it would prove connectivity.
  * The note gives the exhaustive and SAT evidence (SAT results are uncertified).
  * [The funnel fails for simply connected duplexes](notes/DUPLEX.md) gives a checked two-floor counterexample on a hole-free base of 153 cells. Every one of its 28 trits raises the twist. Run `python verify_duplex.py` in `code/twist`.
  * [The funnel holds in every two-floor box](notes/FUNNEL.md) gives a hand proof. In a tiling with the most vertical dominoes in its flip component, an outermost bend always gives a twist-lowering trit, because its fourth corner exists in a rectangle. It also gives finite checks on three floors.
  * [A single excursion raises the best vertical count in two floors](notes/EXCURSION.md) proves by hand that every twist-zero flip component of a two-floor box reaches one with more vertical dominoes through twist ±1. With the funnel this gives a proof of two-floor connectivity that uses only the rectangle boundary. The note also shows that an $a\times b\times4$ box is connected exactly when every tiling can reach a tiling with no vertical domino crossing the middle plane.
  * [How many trits does the middle cut cost?](notes/MIDDLECUT.md) shows that no fixed number of trits always lowers the minimum number of verticals crossing that plane. A family of $2\times4n\times4$ tilings needs exactly $2n$.
    * It states a one-trit descent conjecture that would imply connectivity of every $a\times b\times4$ box.
    * The conjecture passes every exhaustive test through bases 2×12, 3×6 and 4×5, and an uncertified search of isolated tilings of 6×6×4.
    * Some cases are proved.
  * [One trit at a minimum of two middle crossings](notes/TWOCROSSINGS.md) proves that conjecture for every component whose minimum has two middle crossings, including cycles around the crossings. Four or more crossings remain open.
* [Crossing loops in boxes of every height](notes/LOOPS.md) pairs the floors of a box of any even height. A box is connected if and only if every tiling can lose its crossing loops, the curves that thread between pairs of floors.
  * The one-trit descent holds on 15 exhaustive boxes of 6 to 12 floors, $2.57\cdot10^{13}$ tilings, with an independent replay of every certificate.
  * The improving move lies near the outermost point of the loops, except where a loop runs straight up through a pair. There the nearest four-floor window can be stuck (certified examples).
  * The note proves the identities behind a split of the twist into pairs of floors, and shows that the resulting enclosure count changes under flips.
  * A four-floor rule at the outermost point, LP1′, held at 117,757 test windows but is false: certified 7×7×8 and 8×8×8 tilings have no move at all in that window, and improve two floors lower or higher. Run `python frozen_windows.py` in `code/twist`. Without holes, no fixed radius around the outermost point suffices for tilings that are not minimizers.

The proofs identify the finite computations they use. The accompanying certificates and independent checks include the local rematching verifier from the [original box-dimer repository](https://github.com/SeanHiseman/box-dimer-flip-trit/tree/f45396e565ac995968fabeba32c08b81d3e7fe84).

## Layout

* `paper/every-box/`: the PDF proof for every box, its HTML source, the programs that draw its figures and test its parity lemma, and `build.py`, which prints it with headless Chrome or Edge.
* `paper/`: the PDF proof for boxes with a side of length three, its HTML source and its own `build.py`.
* `notes/`: the notes linked above.
* `trace/`: the record of the AI session that found the proof in `paper/every-box/`, in the pc-trace/1 format of Physics Commons.
* `code/flow/`: the programs, stored tilings and logs for [EVERYBOX](notes/EVERYBOX.md). They need only the standard libraries of Python and Node.
* `submission/`: the same Lean proof in one file, for the Physics Commons checker.
* `code/lean/`: the Lean 4 proof of the theorem for every box. A reader has to check only the definitions in `DominoBox/Defs.lean`.
* `code/height3/`: the programs and certificates for [HEIGHT3](notes/HEIGHT3.md), including `straight_window.py`, the checker for the proof.
* `code/cuts/`: the Rust and Python programs for [PC4168](notes/PC4168.md), [WINDOWS](notes/WINDOWS.md) and [AXIS](notes/AXIS.md).
* `code/middle/`: the Rust programs for [MIDDLE](notes/MIDDLE.md).
* `code/excess/`: the certificates `win_out/*.rup.gz` and the standard-library checkers `win_check.py` and `win_check3.py` for [EXCESS](notes/EXCESS.md).
* `code/growth/`: the standard-library programs, stored windows and logs for [GROWTH](notes/GROWTH.md). `check.py` is a separate second program.
* `code/height/`: the programs and logs for [GOODHEIGHT](notes/GOODHEIGHT.md). `plug/` and `sink/` are separate Rust programs without dependencies. `brute.py` and `isolated.py` use only the standard library.
* `code/compression/`: the programs, patterns and logs for [COMPRESSION](notes/COMPRESSION.md). `rup/` and `replay_rs/` are Rust programs without dependencies. `encode.py`, `replay_patterns.py`, `moves.py` and `strip_brute.py` use only the standard library. The others need `python-sat`.
* `code/width/`: the programs, rules and logs for [WIDTH3](notes/WIDTH3.md), [WIDTH4](notes/WIDTH4.md) and [WIDTH5](notes/WIDTH5.md). They need `python-sat`, and the proofs are checked with `code/compression/rup/`.
* `code/tileable/`: the programs for [TILEABLE](notes/TILEABLE.md). All but `sparse.py` need `numpy`.
* `code/nomoves/`: the programs for [NOMOVES](notes/NOMOVES.md). `second_check.py` needs `numpy`, the others only the standard library.
* `code/slab/`: the standard-library programs and stored slabs for [SLAB](notes/SLAB.md).
* `code/cycles/`: the programs for [CYCLES](notes/CYCLES.md).
* `code/layers/`: the programs for [LAYERS](notes/LAYERS.md).
* `code/stairs/`: the programs, logs and certificates for [STAIRS](notes/STAIRS.md), [PATHS](notes/PATHS.md), [TWOSTRIPS](notes/TWOSTRIPS.md), [ROWS](notes/ROWS.md), [COUNTING](notes/COUNTING.md) and [SIDE](notes/SIDE.md). The checkers `verify15.py`, `verify24.py`, `verify_rows.py`, `verify_strips.py` and `gtest/verify_g.py` use only the standard library.
* `code/twist/`: the programs and the certificate `duplex.txt` for [TWIST](notes/TWIST.md), [DUPLEX](notes/DUPLEX.md), [FUNNEL](notes/FUNNEL.md), [EXCURSION](notes/EXCURSION.md), [MIDDLECUT](notes/MIDDLECUT.md), [TWOCROSSINGS](notes/TWOCROSSINGS.md), [LOOPS](notes/LOOPS.md) and [BOX466](notes/BOX466.md). The sweep dumps, certificates and logs for LOOPS are in `six_out/`. The 4×6×6 certificate is `pat_664.txt.gz`. `verify_duplex.py` and the checkers `pat_verify.py`, `pat_audit.py` and `pat_check3.py` use only the standard library. The SAT scripts, and `check_funnel.py` which calls them, need `python-sat`; so do `stress_paths4.py`, `six_stress.py` and `six_taskd.py`.
* `references/`: notes on related papers by others. The papers themselves are kept in `references/papers/` locally and are not in the repository.

Each note says from which folder to run its programs.
