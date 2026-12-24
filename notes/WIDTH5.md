# Boxes 5×7×N, 5×8×N and 5×9×N

2026-12-24. Computer-assisted proof, no outside review. Run the programs from `code/width/`.

**Theorem.** The boxes 5×7×N, 5×8×N and 5×9×N are connected by flips and trits for every even N. The box 6×7×8 is connected.

* A box 5×7×N or 5×9×N has even volume only if N is even. So **every even-volume box 5×7×N and 5×9×N is connected**.
* 5×8×N with N odd is not covered for N ≥ 11. For N ≤ 9 it follows from the other families.

## 1. A cost with a preferred direction

A vertical domino costs 0. A horizontal domino with lowest cell (x,y,z) costs α·r^x s^y t^z, where α depends only on its direction. Then moving an exchange of dominoes by one step multiplies its change of cost by r, s or t. **So whether an exchange lowers the cost does not depend on where it is made.**

Here (r, s, t) = (3, 1, 5), α = 1 for dominoes in direction x and α = 6.3 for direction y.

**Lemma 1.** Let L be a finite list of exchanges A → C. Each consists of flips and trits inside the cells of A and lowers the cost. If the all-vertical tiling is the only tiling of a×b×N, N even, that contains no A, then a×b×N is connected.

*Proof.* Apply exchanges as long as possible. The cost falls strictly and there are finitely many tilings. So this ends, and only at the all-vertical tiling. ∎

[width5_exchanges.txt](../code/width/width5_exchanges.txt) has 1,895 exchanges: all cycles of at most five dominoes that can be made by flips and trits inside their own cells, turned so that the cost falls.

## 2. Cutting at the top

Say that a tiling **avoids** L if it contains no A at any place. Tilings that avoid L and have a horizontal domino on the top floor are called *stuck states*.

**Lemma 2.** Let h be even. Suppose there is no stuck state
* (i) in the closed boxes a×b×f for f = 2, 4, …, h−2, and
* (ii) on the top h floors of a taller box, where verticals may stick out at the bottom.

Then a×b×N is connected for every even N.

*Proof.* Let T be a tiling of a×b×N that avoids L and is not all vertical. Let f be the highest floor with a horizontal domino. Above f there are only verticals. Suppose a vertical joins floors f and f+1. Then N−f is odd, so every column has such a vertical, and floor f has no horizontal domino. Contradiction. So no vertical joins them, N−f is even, f is even, and floors 1 to f are a tiling of a×b×f that avoids L and has a horizontal domino on top. This is excluded by (i) for f < h and by (ii) for f ≥ h. So T does not exist, and Lemma 1 applies. ∎

For one box a×b×N the same proof needs only the closed boxes with f = 2, 4, …, N.

## 3. The computation

| Base | Depth h | Closed boxes f | Longest proof (steps) |
|---|---:|---|---:|
| 5×7 | 8 | 2, 4, 6 | 150,308 |
| 5×8 | 10 | 2, 4, 6, 8 | 410,460 |
| 5×9 | 12 | 2, 4, 6, 8, 10 | 1,148,082 |
| 6×7, only the box 6×7×8 | – | 2, 4, 6, 8 | 423,742 |

* `python width5_check.py exchanges` confirms each exchange: same cells, at most four flips and trits inside them, and a lower cost in exact fractions.
* `python width5_check.py boxes 5 7 8` writes a formula for each case of Lemma 2, lets the solver Glucose refute it with a proof, and checks the proof with [rup](../code/compression/rup/src/main.rs). All are accepted ([log](../code/width/out/width5.txt)). The proofs are not stored. The longest case, 5×9 with 12 floors, takes about 24 minutes.
* *Tests on known families:* depth 4 suffices on 3×5 and depth 6 on 5×5.
* *Control:* with every fourth exchange only (`weak=1`) stuck states exist on 3×5.

The exchanges were found by a separate search. The checker shares no code with it.
