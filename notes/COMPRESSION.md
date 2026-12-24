# Compression alone is enough

2026-12-22. Hand proofs (§1, §3) and a computer-assisted proof (§2), no outside review. Run the programs from `code/compression/`.

The base is a×b with 2 ≤ a ≤ b, the floors are 1, …, n, and t = ⌊(a+b−1)/2⌋. As in [GOODHEIGHT](GOODHEIGHT.md), Q_n(V) is the a×b×n box without its top cells over V. A floor is **idle** if it has no horizontal domino. **E(n)** says that, for every V, every tiling of Q_n(V) reaches by flips and trits one whose top floor is idle.

**Results.**
* **One statement is enough (§1, by hand).** If E(n) holds on every base for one n with 2 ≤ n ≤ b, every even-volume box is connected. Neither tileability nor the joining of components has to be proved separately.
* **New families (§2, computer-assisted).** E(t+1) holds on 4×4, 4×5, 4×6, 4×7, 5×5, 5×6 and 6×6. So **every even-volume box whose two shortest sides are at most 6 is connected**, and so is every even-volume box whose two shortest sides are 4 and 7. New among these are 4×7×N, 5×6×N and 6×6×N.
* **All strips (§3, by hand).** E(n) holds on every 2×b base for every n ≥ t+1.

E(t+1) is open for general bases. Since t+1 ≤ b, it would prove that every even-volume box is connected. Later notes prove E(n) for some n ≤ b on [every 3×b with b ≥ 4](WIDTH3.md) and [every 4×b](WIDTH4.md).

## 1. The reduction

**Theorem 1.** Suppose that for all 2 ≤ a ≤ b, E(n) holds on the base a×b for some n with 2 ≤ n ≤ b. Then every even-volume box is connected.

*Proof.* Induction on volume. Let the sides be a ≤ b ≤ N. If a = 1 the box is planar and flips connect it (Thurston). The 2×2×2 box is connected. So let a ≥ 2 and N ≥ 3.
* E(n) implies E(n+1) ([GOODHEIGHT](GOODHEIGHT.md), Lemma 2), so E(N) holds on a×b.
* So every tiling of a×b×N reaches one with an idle top floor. No top cell is missing, so every top cell is the upper half of a vertical domino. The tiling is S followed by one layer of verticals, with S a tiling of a×b×(N−2).
* That box has even volume and is smaller, so it is connected. Fix one tiling S₀ of it. Every tiling of a×b×N reaches S₀ followed by verticals. ∎

**Corollary 2.** Let 𝓑 be a set of pairs a ≤ b that contains, with (a,b), every pair (a′,b′) with a′ ≤ b′, a′ ≤ a and b′ ≤ b. Suppose E(n) holds for some n ≤ b on each base of 𝓑 with a ≥ 4. Then every even-volume box whose two shortest sides form a pair in 𝓑 is connected.

*Proof.* Boxes with a side of length at most 3 are connected ([README](../README.md)). Otherwise argue as above. The two shortest sides of a×b×(N−2) again form a pair in 𝓑. ∎

An **additive cost** gives every possible domino of the region a number. The cost of a tiling is the sum over its dominoes.

**Lemma 3 (one top domino).** Fix a base, a height n and an additive cost. Suppose every tiling of every Q_n(V) with exactly one horizontal domino on floor n reaches a tiling of smaller cost. Then E(n) holds.

*Proof.* Take a tiling of least cost in its component and suppose floor n is not idle. Delete all its top horizontal dominoes but one, and add their cells to V. By hypothesis moves in this smaller region lower the cost. The deleted dominoes do not interfere, so the same moves lower the cost of the original tiling. Contradiction. ∎

## 2. Seven bases by computer

Let Φ be the sum of z over all horizontal dominoes on floors z. A **descent pattern** is a set of dominoes that flips and trits, using only the cells of these dominoes, turn into a set with smaller Φ.

A formula in Boolean variables says: this is a tiling of some Q_n(V) with exactly one horizontal top domino, and it contains no placement of any listed pattern at a height where Φ falls. If no such tiling exists, Lemma 3 gives E(n).

| Base | Height t+1 | Top dominoes up to symmetry | Patterns | Longest proof (steps) |
|---|---:|---:|---:|---:|
| 4×4 | 4 | 4 | 121 | 762 |
| 4×5 | 5 | 10 | 303 | 7,226 |
| 4×6 | 5 | 12 | 811 | 10,889 |
| 5×5 | 5 | 6 | 724 | 13,787 |
| **4×7** | 6 | 14 | 1,073 | 55,536 |
| **5×6** | 6 | 15 | 1,489 | 119,813 |
| **6×6** | 6 | 9 | 2,725 | 458,793 |

The bases in bold give the new families. The list for 6×6 contains all the others.

**Theorem 4.** Every even-volume box whose two shortest sides are both at most 6, or are 4 and 7, is connected.

*Proof.* The table gives E(t+1), and t+1 ≤ b in each row. Apply Corollary 2 to the pairs below (6,6) together with those below (4,7). ∎

**Checks.**
* *Patterns.* [replay_patterns.py](../code/compression/replay_patterns.py) and the Rust program [replay_rs](../code/compression/replay_rs/src/main.rs) share no code. Each confirms all 2,725 patterns with its own moves. Run `python replay_patterns.py patterns/6x6x6.txt 0/1`.
* *Formulas.* [prove.py](../code/compression/prove.py) writes the 70 formulas with [encode.py](../code/compression/encode.py), lets the solver Glucose write a proof of unsatisfiability for each, and checks the proofs with [rup](../code/compression/rup/src/main.rs). All 70 are verified ([log](../code/compression/out/proofs.txt)). It needs `python-sat`. The proofs are not stored, and their lengths can differ between runs. The longest case takes about 9 minutes.
* *Second encoding.* [check_formula.py](../code/compression/check_formula.py) builds the formulas with separate code and gives them to another solver, CaDiCaL, without proofs. All 70 are unsatisfiable ([log](../code/compression/out/second_check.txt)).

## 3. Every strip

Let a = 2, so t = ⌊(b+1)/2⌋. The columns are x ∈ {0,1}, the rows y = 0, …, b−1. A **y-domino** (x; y,y+1) lies along the long side. A **rung** at y joins the two columns. A cell on floor w is **covered from below** or **from above** if it lies in the vertical domino on floors w−1, w or on floors w, w+1.

Order tilings by (Y, X), first Y. Y is the sum of the floors of all y-dominoes, X the same for rungs.

**Six rules.** Each is a sequence of at most two flips or trits and lowers (Y, X).

1. *Double.* The same edge on floors w−1 and w becomes two verticals.
2. *Sink.* An edge on floor w whose two ends are vertical on floors w−2, w−1 moves to floor w−2.
3. *Parallel.* (0; y,y+1) and (1; y,y+1) on one floor become two rungs.
4. *Trit.* (x; y,y+1) on floor w, a rung at one end on floor w−1, and a vertical on floors w−1, w at (1−x, other end). The y-domino goes down to floor w−1 and the rung up to floor w.
5. *Two rungs below.* (x; y,y+1) on floor w over rungs at y and y+1. The rungs become y-dominoes, and one forms a double with the first. Y falls by 1.
6. *Two verticals beside.* (x; y,y+1) on floor w, and verticals on floors w−1, w at (1−x,y) and (1−x,y+1). The verticals become (1−x; y,y+1) on both floors, and the upper one is parallel to the first. Y falls by 1.

Call a tiling **stuck** if no rule applies.

**Lemma 5.** In a stuck tiling of Q_n(V):
* (a) Under a y-domino (x; y,y+1) on floor w ≥ 2 lie the y-dominoes (x; y−1,y) and (x; y+1,y+2) on floor w−1.
* (b) Under a rung at y on floor w ≥ 2 lie two y-dominoes that leave row y in opposite directions.
* (c) If (x; y,y+1) is a y-domino on floor w, then the cells (1−x,y) and (1−x,y+1) on floor w are not covered from below.

*Proof.* **(c) for floors ≤ w follows from (a) for floors ≤ w.** By reflection let (1−x,y) be covered from below. Then w ≥ 2, and (a) gives (x; y+1,y+2) on floor w−1. Look at the cell (1−x,y+1) on floor w−1. It is not covered from above (rule 6), nor by (1−x; y+1,y+2) (rule 3). Its neighbours (x,y+1) and (1−x,y) are taken. So it is covered from below. This is the same situation one floor lower and one row further. Repeating it leads to a cell of floor 1 covered from below, which is impossible.

Now (a) and (b) by induction on w. Assume (a), (b), (c) for floors below w.

**(a).** Let x = 0, P = (0,y), Q = (0,y+1), and look at P and Q on floor w−1. Neither is covered from above, and they are not covered by the same domino (rule 1). So each is covered from below, by a rung, or by the y-domino that leads away from the other.
* *Both from below:* rule 2. *Both by rungs:* rule 5.
* *P by (0; y−1,y), Q from below.* Then w−1 ≥ 2, and (a) puts (0; y,y+1) on floor w−2. But Q is vertical there.
* *P by a rung, Q from below.* Then w−1 ≥ 2, and (b) gives two y-dominoes under the rung. (0; y,y+1) is impossible because Q is vertical, so one of them is (1; y,y+1) on floor w−2. Hence (1,y+1) on floor w−1 is not covered from below. It is not covered from above (rule 4), and its neighbours (1,y) and Q are taken. So (1; y+1,y+2) lies on floor w−1, next to Q covered from below. This contradicts (c).
* *P by a rung, Q by (0; y+1,y+2).* The cell (1,y+1) on floor w−1 is not covered from above (rule 4) nor by (1; y+1,y+2) (rule 3), and its neighbours (1,y) and Q are taken. So it is covered from below, next to the y-domino (0; y+1,y+2). This contradicts (c).
* The mirror cases are the same. What remains is (a).

**(b).** Look at (0,y) and (1,y) on floor w−1. They are not covered from above, nor by a rung (rule 1). Both from below: rule 2. One from below, the other by a y-domino: against (c). Two y-dominoes in the same direction: rule 3. What remains is (b). ∎

**Theorem 6.** Let b ≥ 2 and t = ⌊(b+1)/2⌋. Every tiling of every Q_n(V) over 2×b reaches one with no horizontal domino above floor t. So E(n) holds for all n ≥ t+1.

*Proof.* The component is finite. Take a tiling in it with least (Y, X). It is stuck.
* *y-domino on floor w.* By (a) there are two on floor w−1 in the same column, side by side, then three, and so on. On floor 1 there are w of them, and 2w ≤ b.
* *Rung at y on floor w ≥ 2.* By (b) and (a), floor 1 has y-dominoes on rows y−w+1, …, y+w−2 of one column and y−w+2, …, y+w−1 of the other. So y−w+1 ≥ 0 and y+w−1 ≤ b−1, which gives 2w−1 ≤ b.

In all cases w ≤ (b+1)/2, also for w = 1. ∎

For odd b a full pyramid reaches floor t, and no rule applies to it:

~~~text
u><><><   du><><u   udu><ud   dodvodo
><><><u   u><><ud   du><udu   odo^dod      (2×7, floors 1 to 4, o = missing)
~~~

**Checks, separate from the proof.** The solver answers have no stored proofs.
* [strip_global.py](../code/compression/strip_global.py): with only the six rules, no stuck tiling has a horizontal top domino at n = t+1 for 2 ≤ b ≤ 14. At n = t there is always one.
* [strip_lemma.py](../code/compression/strip_lemma.py): the induction steps for (a) and (b), in windows with open sides that cover all b and all floors. No failure (`python strip_lemma.py 3 3 1`).
* [strip_brute.py](../code/compression/strip_brute.py): separate move code, on all 4,672 tilings of regions 2×4×3 with one top domino. Each is lowered by at most two moves. One floor lower, 14 of 296 are not.
