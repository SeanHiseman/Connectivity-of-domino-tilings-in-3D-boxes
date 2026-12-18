# Which cells of a layer can be tiled together with everything above? (2026-12-16)

Status: the Counting Lemma is **not proved**. The version with convex sets and unions of two of them is **false** from l = 9. Two replacements are false as well. One step is proved
by hand (Theorem 2). A fresh Codex session checked Fact 1, Lemmas 1 and 2 and Theorem 2 on 2026-12-18. One version is still open (Chain Lemma).

## Setting

L_j = layer j = {u >= 0 : |u| = j}, no low walls. up(S) and down(S) are the neighbors of S in the layer above (j-1) and below (j+1). M_j is the matroid on L_j whose bases are the sets
H for which the layers < j together with H have a tiling; its rank is rho_j = floor((j+1)^2/4), and |L_j| = rho_j + rho_(j+1). r_j is its rank function, r*_j that of the dual,
nullity_j(S) = |S| - r_j(S). A coloop of S is a cell of S in no circuit inside S. A closed set is a set equal to its closure.

H is a basis exactly if |H| = rho_l and |H & F| <= r_l(F) for all closed F without coloops. So the question is: which F are needed, and what is r_l(F)?

## Three false versions

1. **Convex sets {v <= u <= a} and unions of two of them: false at l = 9.** H = the three side rows without two corners has 25 cells = the rank. It is a circuit, and its closure is the
   three rows. A set S with |H & S| > r(S) contains H and lies in the three rows. No two convex sets inside the three rows cover H. (`two_sets_fail.py`. For l <= 8 the set H is larger than
   the rank, so the earlier tests could not see this.)
2. **Every closed set without coloops is a union of convex ones of the same kind: false at l = 11.** F = {u_1 <= 1 or u_2 <= 1} & {u_3 <= 8}, a bent band, has 36 cells = the rank, is a
   circuit and is closed. So the set H = F has no tiling, and **the only condition that shows it is the one for F itself**. Every correct list contains F. The same shape with u_3 <= l-3 is a
   closed circuit for l = 12, 13, 14. (`bent_band.py`, own matching code, imports nothing.)
3. **Explicit formula: false at l = 11.** Put A_0 = F and A_(n+1) = {y in layer l-2n-2 : down(y) inside up(A_n)}. The sum of |A_n| - |up(A_n)| over all n is not always the nullity: for the
   bent band it is 0, the nullity is 1. It was right on every set of the first samples and failed on 6 of 1,244 sets made from holes (`holes.py`).

The number of conditions that cannot be dropped grows with l: at least 2, 3, 6, 8, 11, 16, 21, 30 up to symmetry for l = 4, ..., 11 (`flacets.py`, random search, may be incomplete).
A short fixed list does not exist in the form we hoped for.

## What is proved

**Fact 1 (Rado, j >= 1).** r_j(K) = min over subsets K' of K of |K - K'| + r*_(j-1)(up K'). For K without coloops the minimum is at K' = K. Use l >= 2 for Lemma 2 and Theorem 2.

*Proof.* H has a tiling with the layers < j exactly if H can be matched into L_(j-1) so that the unmatched cells of L_(j-1) form a basis of M_(j-1), that is, the matched ones a basis of
M*_(j-1). Such an H exists by cutting a box tiling (STAIRS.md, Matroid proof). Thus the induced matroid attains the entire dual rank and has precisely these bases. The formula is Rado's theorem. If K' attains the minimum, then
r(K) = |K - K'| + r*(up K') >= |K - K'| + r(K'), so all cells of K - K' are coloops of K. []

Call K *tight* if r_j(K) = r*_(j-1)(up K). In general r_j(K) <= r*_(j-1)(up K).

**Lemma 1.** If K is tight and K <= K^ <= closure(K), then K^ is tight.

*Proof.* Add one cell x at a time. There is a circuit D with x in D <= K + x, and D is tight by Fact 1. By submodularity r*(up K | up D) <= r*(up K) + r*(up D) - r*(up K & up D). The last
term is at least r*(up(D - x)) >= r(D - x) = r(D). So r*(up(K + x)) <= r(K) = r(K + x). []

**Lemma 2.** Let F be closed in M_l, without coloops, and K = L_(l-1) - up(F). Then K is tight.

*Proof.* Let C be the set of coloops of K and K0 = K - C. A cell c outside up(F) is in the dual closure cl* of up(F) exactly if c is in C. Let c be in C. The three cells c+e_m are not in F. F is closed, so
r(F) + 1 = r(F + (c+e_m)) <= r*(up F | up(c+e_m)), and r(F) = r*(up F) by Fact 1. So some up-neighbor c+e_m-e_j of c+e_m is outside cl*(up F), that is, in K0. Here j = j(m) is not m, because
c itself is in C. Then c-e_j is an up-neighbor of a cell of K0. Since j(m) is never m, the numbers j(1), j(2), j(3) are not all equal. So at least two of the at most three up-neighbors
of c are in up(K0), and c has at most one new one. Hence r*(up K) <= r*(up K0) + |C| = r(K0) + |C| = r(K), with Fact 1 for K0. []

The proof uses that c has all three down-neighbors c+e_m. Next to a low wall of a box this fails (two down-neighbors can give j(1) = j(2)), so Lemma 2 and Theorem 2 are not proved
with walls.

**Theorem 2.** Let F be closed in M_l, without coloops. Let F1 be the closure of L_(l-1) - up(F) in M_(l-1), and A1 the set L_(l-2) - up(F1) without its coloops. Then

    nullity_l(F) = |F| - |up F| + nullity_(l-2)(A1)        and        down(A1) <= up(F).

*Proof.* For tight K, r_j(K) = |up K| - rho_(j-1) + r_(j-1)(L_(j-1) - up K). Use this for F (tight by Fact 1) and for F1 (tight by Lemmas 1 and 2), and r(F1) = r(L_(l-1) - up F). With
|L_(l-2)| = rho_(l-1) + rho_(l-2) this gives the formula; leaving out coloops does not change the nullity. A cell of A1 has no down-neighbor in F1, so all of them are in up(F). []

## What is open

**Chain Lemma (open).** H is a basis of M_l exactly if |H| = rho_l and, for all chains A_0 in L_l, A_1 in L_(l-2), A_2 in L_(l-4), ... with down(A_(n+1)) <= up(A_n),

    |H & A_0| + |A_1| + |A_2| + ... <= |up A_0| + |up A_1| + |up A_2| + ...

"Only if" is Hall's condition. For "if" one needs: the nullity of every closed F without coloops is the sum of |A_n| - |up A_n| for some chain with A_0 = F. Theorem 2 gives the first step.
**If A1 is closed in M_(l-2), the argument repeats. A1 is not always closed** (122 of 893 sets below), and then Lemma 2 does not apply to it. This is the gap.

Even if it is true, this is a weaker tool than the one planned for the Exchange Claim (X): the sets F are not only convex sets, and there is no bound on their number.

## Tests (exact matching, no certificates)

| What | Result | Script, log |
|---|---|---|
| Theorem 2, l = 6, 8 to 13, 15 | right on all 893 sets F | `chain.py`, `logs/chain_*.txt` |
| Chain Lemma on the same sets (the smallest optimal white set is a chain) | right on all 893 | same |
| Same chain as in version 3, but stopped at the best place | right on all 893; only 2 of them tell it apart from version 3 | same |
| Lemmas 1 and 2, l = 6 to 13 | right on all 548 sets F | `recursion.py`, `logs/recursion_*.txt` |
| Explicit formula (version 3), l = 8 to 14, 16 | wrong on 6 of 1,244 sets | `holes.py`, `logs/holes_*.txt` |

The samples are random and favor simple shapes. Version 3 survived several hundred sets before a better sampler broke it, so the chain results are weak evidence.

## What did not work

A proof of the Chain Lemma from two neighboring layers alone. The planar statement that would be needed ("claim (B)" in `claim_b.py`) is false already for s = 2; the walls help both sides.
