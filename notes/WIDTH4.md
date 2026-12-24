# Every box with a side of length four

2026-12-22. Computer-assisted proof, no outside review. Run the programs from `code/width/`.

Notation as in [COMPRESSION](COMPRESSION.md): Q_n(V) is the a×b×n box without its top cells over V, and E(n) says that, for every V, every tiling of Q_n(V) reaches by flips and trits one whose top floor has only vertical dominoes.

**Theorem 1.** Let b ≥ 8 and n ≥ ⌊(b+9)/2⌋. On the base 4×b every tiling of Q_n(V), for every V, reaches one with no horizontal domino on floor n. So E(n) holds, and ⌊(b+9)/2⌋ ≤ b.

**Theorem 2.** Every even-volume box with a side of length four is connected.

*Proof of Theorem 2.* Let the pairs in [COMPRESSION](COMPRESSION.md), Corollary 2, be all (a′,b′) with a′ ≤ 4. The bases 4×4 to 4×7 are in its §2, and Theorem 1 gives E(b) for b ≥ 8. ∎

The proof of Theorem 1 is one finite induction for all b at once.

## 1. Setting

The base has four columns and the rows 1, …, b. Floors are counted from 1. There are four kinds of horizontal dominoes: x0 and x1 lie across the columns (outer pair, middle pair), y0 and y1 lie along the rows (outer column, inner column).

**Order.** Compare (Y, X), first Y. Y is the sum of the floors of all y-dominoes, X the same for x-dominoes.

**Rules.** [width4_rules.txt](../code/width/width4_rules.txt) lists 5,548 sets of dominoes. In each of them at most six flips and trits, using only the cells of these dominoes, lead to a smaller (Y, X), at every height at which the rule is used. A tiling is **stuck** if it contains none of these sets, also reflected.

Every tiling reaches a stuck one, because (Y, X) falls with every rule.

## 2. The induction

**Statements.** [width4_statements.txt](../code/width/width4_statements.txt) lists 63 statements (A, t, c, c′): in a stuck tiling the dominoes A do not occur with their top on a floor w with w ≥ t, w − l ≥ c and w − l′ ≥ c′. Here l and l′ are the numbers of rows between A and the two end walls. A condition may be absent, or fix l exactly. The reflections of the base are included. Six statements are about one domino, 31 about two, 23 about three and three about four or five.

Four of them bound the height. A domino on floor w with l rows between it and an end wall does not occur in a stuck tiling if

| Kind | |
|---|---|
| x0 | w − l ≥ 5 |
| x1, y0, y1 | w − l ≥ 4 |

**Induction.** Take a violation with the lowest top floor w, and on that floor the first statement in the list. Look at a window around it: up to 4 rows on each side, and all floors up to w, or the top 6 floors if w ≥ 7. A side with fewer than 4 rows ends at the wall, otherwise it is open. If w ≥ 7 the window is open below. In the window no rule applies, no statement is violated below floor w, and no earlier statement is violated on floor w. A hypothesis is used only if its conditions hold for every position (w, l, l′) that gives this window. If no such window exists, there is no violation.

These are 2,649 windows, and they cover all b ≥ 8 and all heights. None exists (§3).

*Proof of Theorem 1.* An x-domino has l + l′ = b − 1, so the nearer end wall is at most ⌊(b−1)/2⌋ rows away, and w ≤ ⌊(b−1)/2⌋ + 4 = ⌊(b+7)/2⌋. A y-domino has l + l′ = b − 2, so w ≤ ⌊(b−2)/2⌋ + 3. So a stuck tiling has no horizontal domino above floor ⌊(b+7)/2⌋. ∎

## 3. Checks

| Check | Result |
|---|---|
| `python width4_check.py rules`: every rule, by breadth-first search over flips and trits inside its cells | all 5,548 confirmed, at most six moves |
| `python width4_check.py windows`: every window. The windows of one shape form one formula, Glucose refutes it with a proof, and [rup](../code/compression/rup/src/main.rs) checks the proof | all 2,649 windows, in 232 formulas, refuted and accepted |
| Must fail: x0 with w − l ≥ 4 in place of 5 (`control=weak`) | rejected, a window with a tiling appears (`windows 4/14 control=weak`) |
| Must fail: without the 470 rules that need six moves (`control=five`) | rejected, in every part that was run |

The logs are in [out/width4.txt](../code/width/out/width4.txt). The checker was written from the description in §2 and shares no code with the search that found the certificate. Two further checkers with their own window code and other solvers agreed. They are not included.
