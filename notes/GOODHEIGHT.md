# One good height is enough

2026-12-22. Hand proofs (§1, §3) and exact computations (§2), no outside review. Run the programs from `code/height/`.

**Results.**
* **One good height (§1, by hand).** If at some height n every balanced pattern of missing top cells leaves a region that can be tiled and is connected, the a×b×N box is connected for every N ≥ n of even volume.
* **Two new families (§2, computer-assisted).** **4×6×N is connected for every N**, and **5×5×N is connected for every even N**. Even N was already known for 4×6 ([EXCESS](EXCESS.md)).
* **Compression (§3, by hand).** If at one height every tiling can be moved until its top floor has no horizontal domino, the same holds at every greater height. Over a base of even area with both sides at least 3, all sufficiently tall boxes are then connected. The last step uses a theorem of Saldanha.
* **A limit (§4).** A 7×7×3 example shows that one natural shortcut is false.

## 1. The lemma

Fix an a×b base. For a set V of base sites, **Q_n(V)** is the a×b×n box without its top-floor cells over V. Call V **balanced** at height n if Q_n(V) has equally many cells of each colour. Height n is **good** if for every balanced V the region Q_n(V) has a tiling and all its tilings are joined by flips and trits.

**Lemma 1.** If n is good, then n+1 is good. Hence a×b×N is connected for every N ≥ n of even volume.

*Proof.* Let V be balanced at height n+1, and let R be the set of sites not in V.
* *Tileable.* Put verticals on floors n, n+1 over all of R. What remains is Q_n(R). It is balanced, so it has a tiling.
* *Connected.* Take a tiling of Q_{n+1}(V). Let P be its set of top-floor horizontal dominoes and W the sites of R that P does not cover. The sites of W carry verticals on floors n, n+1, and the rest is a tiling of Q_n(W).
  * Suppose P contains a domino e = xy. Then W ∪ {x,y} is balanced at height n, so Q_n(W ∪ {x,y}) has a tiling. Adding e on floor n gives a tiling of Q_n(W) with e on its top floor. Since n is good, moves inside Q_n(W) reach it. Now flip the two copies of e on floors n and n+1 into verticals over x and y. P has lost a domino.
  * Repeat until P is empty. The tiling is now the verticals over R together with a tiling of Q_n(R). All tilings of Q_n(R) are joined, so all tilings of Q_{n+1}(V) are.
* The box is Q_N(∅). ∎

## 2. Good heights

For each base the programs find the classes of tilings of Q_n(V) for all balanced V, height by height, until a height is good. Write t = ⌊(a+b−1)/2⌋.

| Base | Balanced V (at the good height) | First good height | t |
|---|---:|---:|---:|
| 2×3 | 20 | 2 | 2 |
| 2×4 | 70 | 2 | 2 |
| 2×5 | 252 | 3 | 3 |
| 2×6 | 924 | 3 | 3 |
| 2×7 | 3,432 | 4 | 4 |
| 2×8 | 12,870 | 4 | 4 |
| 3×3 | 126 | 3 | 2 |
| 3×4 | 924 | 3 | 3 |
| 3×5 | 6,435 | 3 | 3 |
| 3×6 | 48,620 | 4 | 4 |
| 3×7 | 352,716 | 4 | 4 |
| 4×4 | 12,870 | 3 | 3 |
| 4×5 | 184,756 | 4 | 4 |
| 4×6 | 2,704,156 | 4 | 4 |
| 5×5 | 5,200,300 | 4 | 4 |

By Lemma 1 each row proves that a×b×N is connected for every N of even volume from the good height on. Lower N are boxes with a side of length at most 3, which are known ([README](../README.md)).
* **4×6:** new for odd N ≥ 7.
* **5×5:** new for even N ≥ 6. For odd N the volume is odd.
* The other rows were known.

**Conjecture H.** For all 2 ≤ a ≤ b, height t+1 is good. Since t+1 ≤ b, this would prove that every even-volume box is connected: take N to be the longest side. It holds on every base in the table and is open in general. The tiling half is proved: every balanced V can be tiled at every height n ≥ t ([TILEABLE](TILEABLE.md)).

**Programs.**
* [plug](../code/height/plug/src/main.rs) keeps the exact classes at each height, by recursion on the top floor. It uses the symmetries of the base. Run `cargo run -- a b nmax threads`.
* [sink](../code/height/sink/src/main.rs) is a separate program without symmetry. It moves top dominoes down as in Lemma 1 and tries flips and trits on the top floor only where that is not enough. Every class it reports is joined by moves written out in the source. The arguments are the same.
* [brute.py](../code/height/brute.py) lists all tilings cell by cell. It agrees with plug at every V on 2×3×2, 2×3×3, 2×4×2, 2×4×3, 2×5×2, 3×3×2, 3×3×3 and 3×4×2.

plug and sink agree at every height, on the number of patterns V that can be tiled and on the number with several components, for all 15 bases in the table. Logs are in [out/](../code/height/out). plug takes about 3 minutes on 4×6 and 10 minutes on 5×5. sink takes about 12 and 37 minutes.

## 3. Compression

A floor is **idle** if it has no horizontal domino. For n ≥ 2 let **E(n)** be the statement: for every V, every tiling of Q_n(V) reaches, by flips and trits, a tiling whose top floor is idle.

**Lemma 2.** E(n) implies E(n+1). Moreover, if E(n) holds, Q_{n+1}(V) has at most as many components as Q_n(R), where R is the set of sites not in V.

*Proof.* Take a tiling of Q_{n+1}(V), with P and W as in §1 and e = xy in P. By E(n), moves inside Q_n(W) make floor n idle there. Since x and y are not in W, both carry verticals on floors n−1, n. Flip these to two copies of e, on floors n−1 and n. Then flip the copies on floors n and n+1 to verticals. P has lost a domino. Repeat until the top floor is idle. The tiling is then the verticals over R and a tiling of Q_n(R), so every component of Q_{n+1}(V) contains the image of a component of Q_n(R). ∎

**Lemma 3 (idle pairs slide).** If floors i and i+1 are idle, flips inside floors i, i+1, i+2 give a tiling in which floors i+1 and i+2 are idle.

*Proof.* Let xy be a horizontal domino on floor i+2. The cells of x and y on floor i+1 are covered from below, because floor i+1 is idle and the cells above them are taken. So floors i, i+1 have verticals over x and y. Flip them to horizontal dominoes on floors i and i+1, then flip the copies on floors i+1 and i+2 to verticals. After doing this for every horizontal domino of floor i+2, floors i+1 and i+2 have none. ∎

**Lemma 4.** E(n) holds for some n if and only if, in every tiling of the half-infinite prism over the base, finitely many flips and trits produce two consecutive idle floors.

*Proof.* Suppose E(n) holds. By Lemma 2, E(n+1) holds too. Cut a tiling of the prism after floor n+1. The lower part is a tiling of some Q_{n+1}(V). By E(n+1) moves make floor n+1 idle, which leaves a tiling of Q_n(R) below its verticals. By E(n) moves make floor n idle as well.

Conversely, suppose E(n) fails for every n ≥ 2. Call a tiling of Q_n(V) *stuck* if it reaches no tiling with an idle top floor.
* If T is a stuck tiling of height n ≥ 3, it reaches a tiling whose first n−1 floors are stuck. Otherwise the step in the proof of Lemma 2 could always be made, and T would reach an idle top floor.
* Repeating this inside the first n−1 floors, and so on downwards, T reaches a tiling whose first m floors are stuck for every m with 2 ≤ m ≤ n.
* So such tilings exist at every height n. Each height has finitely many, and cutting one of them gives another. By König's lemma there is a tiling of the prism whose first m floors are stuck for every m ≥ 2.
* Suppose finitely many moves gave it two consecutive idle floors. Choose m so that these floors and all the moves lie in the first m floors. By Lemma 3 the idle pair slides up to floors m−1 and m. Then the first m floors were not stuck, a contradiction. ∎

**Theorem 5.** Let a, b ≥ 3 with ab even, and suppose E(n) holds for some n. Then there is N₀ such that a×b×N is connected for every N ≥ N₀.

*Proof.* Let v be the all-vertical tiling of two floors, and write tilings stacked on each other as products. We use the twist Tw: it is unchanged by flips, changes by ±1 under a trit, adds up under stacking, changes sign under reflection, and Tw(v) = 0.
1. Let T be a tiling of a×b×N with N ≥ n. By Lemma 2, E(N) holds, so T reaches a tiling with an idle top floor. No top cell is missing, so its top two floors form v. Repeat while the remaining height is at least n. So T reaches S·v^j, where S has height m ∈ {n−2, n−1}.
2. Let B be the largest |Tw(S)| over the finitely many such S. The base contains a 3×3 square. The 3×3×2 box has 229 tilings. Two of them, mirror images, admit no flip, and the other 227 are joined by flips. Trits lead from each of the two into the 227, which include the all-vertical tiling. So v is joined by flips and one trit to a two-floor tiling u₊ of twist 1, and likewise to one u₋ of twist −1. If j ≥ B, replace |Tw(S)| of the copies of v by u₊ or u₋, whichever has the sign opposite to Tw(S). The result has twist 0 and at least N − m − 2B idle floors.
3. A rectangle of even area with both sides at least 3 is regular (Saldanha, [arXiv 1912.12102](https://arxiv.org/abs/1912.12102), Theorem 1). So there is a constant M such that two tilings of a×b×N with equal twist and at least M idle floors each are joined by flips ([arXiv 2007.09500](https://arxiv.org/abs/2007.09500), Proposition 2.1). For N ≥ n + 2B + M all tilings of a×b×N are therefore joined. ∎

E(n) for some n is open for general bases. A good height implies E at the next height. If E(n) holds with n ≤ b on every base a×b, a ≤ b, then every even-volume box is connected ([COMPRESSION](COMPRESSION.md)).

## 4. A shortcut that fails

If Q_{n−2}(V) has a tiling, then Q_n(V) has one with two idle floors on top. One might hope that Q_n(V) is then always connected. **This is false.** The tiling below of 7×7×3 minus 23 top cells admits no flip and no trit. Yet the uncovered pattern V can be tiled over in one floor, so Q_3(V) has other tilings. Floors are shown from bottom to top. `u` and `d` mark a vertical domino's lower and upper cell, and `o` a missing cell.

~~~text
><><><^  u><><^u  doo^><d
^><><^v  ><><^v^  ^oovo^o
v^><^v^  ^><uv^v  voodovo
^v^uv^v  v^uduv^  ><dod><
v^v><v^  ^v^u><v  ooodoo^
^v><><v  v^v><u^  ooo^odv
v><><><  uv><><v  d><vooo
~~~

[isolated.py](../code/height/isolated.py) checks this from the picture.
