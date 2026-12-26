# A machine-checked proof: every box of even volume is connected by flips and trits

2026-12-26. Lean 4.33.1 with Mathlib v4.33.1. The theorem is `box_connected` in [Main.lean](DominoBox/Main.lean):

```lean
theorem box_connected (a b n : ℕ) (hV : Even (a * b * n)) (𝒯 𝒯' : Finset (Finset Cell))
    (h : IsTiling (box a b n) 𝒯) (h' : IsTiling (box a b n) 𝒯') : Joined 𝒯 𝒯'
```

There is no `sorry`. `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`, the standard axioms of Lean.

## What a reader has to check

Only [Defs.lean](DominoBox/Defs.lean), 58 lines: `box`, `units`, `IsTiling`, `Perp`, `Flip`, `Trit`, `Move`, `Joined`. Lean checks everything else.

[Test.lean](DominoBox/Test.lean) tests these definitions. The search programs in it are proved to agree with the definitions.

| Box | Tilings | Result |
|---|---|---|
| 2×2×2 | 9 | all joined |
| 3×3×2 | 229 | two have no flip; all joined by flips and trits, not by flips alone |

[Sanity.lean](DominoBox/Sanity.lean) proves that a move turns a tiling of a region into a tiling of the same region.

## Where the Lean proof differs from the written proof

Lemma and section numbers refer to [EVERYBOX](../../notes/EVERYBOX.md).

**Lemmas 2 and 3 are replaced by a local rule.** There is no closed curve, no inside or outside, no parity lemma and no non-crossing pairing.

*The sign.* For a side g of a site let n(g) be the number of dominoes, in both floors, that cross g. Give g the colour n(g) mod 2 if g is vertical in the plan, and n(g) + 1 mod 2 if it is horizontal. At a vertex v of a site t, let g and g′ be the two sides of t at v. One is vertical and one is horizontal, and d_v(t) = n(g) + n(g′). So their colours differ exactly when d_v(t) is even, that is, when a line has an end there. The **sign** of an end is the colour of the side on its left.

Three facts, all finite checks in [Local.lean](DominoBox/Local.lean) and [Paths.lean](DominoBox/Paths.lean):

1. At every vertex except the box corners, as many lines of each sign enter as leave.
2. In a site covered by two horizontal dominoes there is at most one arc of each sign, and it keeps its sign.
3. Let a domino join a white site w and a black site b. If a line leaves w and a line of the same sign enters b, both use the same vertex.

*Lemma 3 follows at once.* Take a shortest path in the flow of one sign. It meets each vertex at most once. By fact 2 it uses each site at most once. By fact 3, if a domino joins two covered sites of the path, they are consecutive, the white one first.

*Lemma 5* needs no lines either. Take the set of all (vertex, sign) pairs that the flow reaches from the black verticals, and add up fact 1 over this set.

Other differences:

* Flip connectivity of rectangles is proved directly ([Planar.lean](DominoBox/Planar.lean)), without height functions.
* Balance (1) comes from the same flow identity.
* A side of length 1 needs no separate case.
* The coordinates are permuted so that the first side is even.

## Files

| File | Content | In EVERYBOX |
|---|---|---|
| `Defs` | the definitions | §1 |
| `Fn`, `Trit` | tilings as functions, one flip, one trit | |
| `Local` | the flow and its sign in one site and at one vertex | §2, Lemma 1 |
| `Slab`, `Moves`, `Steps` | the three moves in a 2×2×2 block | table in Lemma 4 |
| `Exec` | a path without conflicts is carried out | Lemma 4 |
| `Flux` | conservation, summed over the rectangle | Lemma 1 |
| `Paths` | paths without conflicts | Lemmas 2 and 3 |
| `Prop6`, `SlabThm` | the count in one slab | (1), Lemma 5, Proposition 6 |
| `Count` | two neighbouring slabs, no verticals | §6 |
| `Planar` | tilings without verticals | end of §6 |
| `Transport`, `Main` | sets and functions, coordinates, the theorem | §1 |
| `Sanity`, `Test` | checks of the definitions | |

## Running it

`lakefile.toml` and `lean-toolchain` name the versions, so `lake exe cache get` and `lake build` in this folder should compile everything. That route is untested. The check recorded in [check.txt](check.txt) called `lean` directly on the 18 files with an installed Mathlib v4.33.1, and then replayed the compiled files with `leanchecker`. The replay covers these 18 files and takes Mathlib as given.

## The official statement of PC-4168

[submission/Solution.lean](../../submission/Solution.lean) contains these files in one, without `Test`. Its last part translates tilings into perfect matchings of the grid graph and proves the theorem of the Physics Commons checker, `boxDimerMoveGraph_connected`. The definitions at its top are the official ones.

On 2026-12-26 `lake comparator` accepted this file with Lean 4.35.0 and Mathlib v4.35.0. It was run on Windows without its sandbox. It checks that the statement is the official one, that only the three standard axioms are used, and that the kernel accepts the proof.
