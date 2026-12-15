# Connectivity of domino tilings in three-dimensional boxes

A domino covers two face-adjacent cells. A flip switches two dominoes in a square. A trit switches three mutually perpendicular dominoes in a unit grid cube. Do these moves connect all tilings of every rectangular box of even volume?

**The general question remains open here.** The following results give connected families, obstructions to local methods, and necessary conditions for a counterexample.

## Connectivity and cuts

* [Cuts in domino tilings of three-dimensional boxes](PC4168.md) proves connectivity for every even-volume box with two side lengths equal to one of $(3,3),(3,4),(4,4),(3,5),(3,6),(4,5),(3,7)$. The third side is unrestricted. No single window height works for every rectangular base.
* [Independent boundary holes](WINDOWS.md) gives frozen windows, explicit escapes after attaching a floor, and a box tiling where reaching a cut requires an initial increase in the vertical domino count.
* [Sparse interior floors](MIDDLE.md) proves connectivity to a parallel tiling in height three with at most six horizontal dominoes on the middle floor. It also proves cut criteria for arbitrarily many separated groups in taller boxes.

## Results for unbounded dimensions

* [End-floor reachability](AXIS.md) classifies the components under flips in planes containing one chosen axis and gives a matching criterion for reaching an end cut.
* [Spanning chains](CHAINS.md) gives an invariant for flips in one direction and a minimum cut algorithm for optimizing the number of chains by rearranging one floor.
* [Two floors with missing boundary cells](BOUNDARY.md) proves connectivity for arbitrary omissions along one side, with at most one missing cell at each site. It also gives a criterion for cutting off a side face in a box of arbitrary even height.
* [Interior bands](STRIPS.md) proves that a band of $4w+2h+2$ consecutive rows in a $w\times l\times 2h$ box gives a reachable cut if no domino in the band crosses between different pairs of floors. It also proves connectivity for two floors with missing cells on opposite ends when the length is at least twice the width, with at most one missing cell per site. [The flow bound](STRIPS.md#6-a-bound-in-terms-of-the-signed-flow) shows why the required length can grow linearly with height when the exterior is fixed.
* [Alternating cycles](CYCLES.md) reduces connectivity to a condition on families of disjoint chordless cycles with a freely chosen complementary tiling. The condition holds for families on at most seventeen sites in every box.
* [A height function for boxes with a side of length three](HEIGHT3.md) shows that the alternating sum of the three floor heights is an ordinary planar height function, which flips and trits change at one corner at a time. This reduces connectivity of every $3\times M\times N$ box to a statement about planar data, the witness-pair conjecture: every height class with a nonplanar height has two corners whose height difference exceeds every planar one and which can be pushed toward each other. A finite search over rows proves the conjecture for every base with a side of length at most five, which gives a second proof that the $3\times3\times N$, $3\times4\times N$ and $3\times5\times N$ boxes are connected. The conjecture holds in every height class of every base enumerated, up to $18{,}723{,}483$ classes, always with corners at most two steps apart. A stronger steep-edge conjecture, with adjacent corners, holds in random and adversarially chosen classes up to $30\times30$ but fails on the $4\times6$ base.
* [Midpoint conflicts](MIDPOINT.md) characterizes the obstruction from winding at fixed common holes and gives a cut with a single common hole. In every $3\times M\times 2h$ box with $h\ge2$, each component has a minimum-conflict representative whose projection has only paths, monotone along the strip after removing their endpoints.

The proofs identify the finite computations they use. The accompanying certificates and independent checks include the local rematching verifier from the [original box-dimer repository](https://github.com/SeanHiseman/box-dimer-flip-trit/tree/f45396e565ac995968fabeba32c08b81d3e7fe84).
