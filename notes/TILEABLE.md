# The height from which every top pattern can be tiled

2026-12-22. Hand proofs, no outside review. Exact checks in §4. Run the programs from `code/tileable/`.

The base is a×b with 2 ≤ a ≤ b, S is its set of sites, and the floors are 1, …, n. As in [GOODHEIGHT](GOODHEIGHT.md), Q_n(V) is the a×b×n box without its top cells over V, and V is **balanced** if Q_n(V) has equally many cells of each colour. Write t = ⌊(a+b−1)/2⌋.

**Results.**
* **Theorem A.** For every n ≥ t and every balanced V, Q_n(V) has a tiling. For t ≥ 2 this fails for some V at n = t−1, so t is sharp.
* **Theorem B.** For n ≥ t+1, height n is good (all Q_n(V) with V balanced are connected) if and only if Q_{n−1}(R) is connected for every balanced R with no two adjacent sites. On 4×5 this leaves 675 sets out of 184,756.

## 1. Tilings as disjoint paths

Let W_k be the set of sites with x+y ≡ k (mod 2). So W_0 contains the corner (0,0) and |W_0| ≥ |W_1|. On floor k call the cells over W_{k−1} black and those over W_k white.

Take the vertices (s,k) for s in S and 0 ≤ k ≤ n. Put an arrow (s,k−1) → (s,k) for every s, and an arrow (s,k−1) → (s′,k) whenever s ∈ W_{k−1} and s′ is a neighbour of s. Let P = (V ∩ W_{n−1}) ∪ (W_n \ V).

**Lemma 1.** V is balanced if and only if |P| = |W_0|. Then the tilings of Q_n(V) correspond to the families of |W_0| vertex-disjoint paths from W_0×{0} to P×{n}.

*Proof.* Black minus white cells in Q_n(V) is |W_0| − |W_n| − |V∩W_{n−1}| + |V∩W_n| = |W_0| − |P|. For the second part, an arrow that changes site is a horizontal domino on floor k. Let p_k(s) = 1 if a path visits (s,k). For 1 ≤ k ≤ n put a vertical from floor k to k+1 over s when s ∈ W_{k−1} and p_k(s) = 1, or s ∈ W_k and p_k(s) = 0. For k = n this means that the cell (s,n) is missing. Check a cell (s,k):
* *Black (s ∈ W_{k−1}).* If p_{k−1}(s) = 0, it is covered from below. No path can enter s, so p_k(s) = 0 and nothing goes up. If p_{k−1}(s) = 1, it is not covered from below, and the path either leaves (horizontal) or stays (vertical up).
* *White (s ∈ W_k).* If p_{k−1}(s) = 1, it is covered from below. The path stays, no other enters, and nothing goes up. If p_{k−1}(s) = 0, either a path enters (horizontal) or p_k(s) = 0 (vertical up).

So every cell is covered once. The construction can be reversed. ∎

By Menger's theorem, Q_n(V) has a tiling exactly when every vertex set C that meets all paths from W_0×{0} to P×{n} has |C| ≥ |W_0|.

**Chains.** Let C be such a set. A vertex (s,k) with k ≥ 1 and s ∈ W_{k−1} can only be entered from (s,k−1), so we may replace it in C by (s,k−1). Hence assume s ∈ W_k for all (s,k) in C. Let Z_k be the set of s ∈ W_k such that (s,k) can be reached from W_0×{0} avoiding C, and Z_{−1} = ∅. The sites reached at time k are then Z_k ∪ Z_{k−1}. With N(·) for the neighbours in the grid,

  Y_0 = W_0, Y_k = N(Z_{k−1}) ∪ Z_{k−2} (k ≥ 1), C_k = Y_k \ Z_k, |C| ≥ Σ_{k≥0} |C_k|.

No site of P is reached at time n, so |Z_n| + |Z_{n−1}| ≤ |S| − |W_0| = |W_1|. Since |C_0| = |W_0| − |Z_0|, Theorem A at n = t follows from

  **(1)** |Z_n| + |Z_{n−1}| ≤ |W_1| implies Σ_{k=1}^{n} |C_k| ≥ |Z_0|.

## 2. An isoperimetric inequality in a quadrant

**Lemma 2.** Let K be a finite set of sites of one class in the quadrant x, y ≥ 0, and g = |N(K)| − |K|. Then g ≥ 0 and |K| ≤ g². If the corner (0,0) is not in the class of K, then |K| ≤ g(g−1).

*Proof.* Link two sites of K if they have a common neighbour. Different components have disjoint neighbourhoods, so |K| and g add up. Since Σ g_i² ≤ (Σ g_i)² and Σ g_i(g_i−1) ≤ (Σ g_i)(Σ g_i − 1) for integers g_i ≥ 1, assume K is connected and not empty.

Let m_d and N_d count the sites of K and of N(K) on the diagonal x−y = d. Linked sites differ by 0 or ±2 in d, so the d with m_d > 0 are consecutive in steps of 2. For d ≥ 0:
* N_{d+1} ≥ m_d, by (x,y) → (x+1,y).
* If d ≥ 1 and m_d > 0, then N_{d−1} ≥ m_d + 1. The steps (x,y) → (x−1,y) and (x,y) → (x,y+1) stay in the quadrant and shift x+y by −1 and +1, and (A−1) ∪ (A+1) has more elements than A.

The mirror statements hold for d ≤ 0. Write T(j) = j(j+1)/2 for j ≥ 0. T is convex.

*Corner in the class (d even).* Let c = m_0. For i ≥ 0 let e₊ be the sum of max(0, m_{2i+2}+1−m_{2i}) over all i with m_{2i+2} > 0, and define e₋ on the other side in the same way. Adding the bounds for all odd diagonals, and noting that m_0 is used on both sides, gives g ≥ c + e₊ + e₋.
* If c > 0, then m_{2i} ≤ c − i + e₊ as long as m_{2i} > 0, and the same on the other side. So |K| ≤ c + T(c+e₊−1) + T(c+e₋−1). By convexity the worst case puts all of g−c on one side: |K| ≤ c + T(g−1) + T(c−1) = g(g−1)/2 + c(c+1)/2 ≤ g².
* If c = 0, K lies on one side, and |K| ≤ T(e₊−1) ≤ T(g−1) ≤ g².

*Corner not in the class (d odd).* Let c = N_0, and let e₊ collect max(0, m_{d+2}+1−m_d) over odd d ≥ 1 with m_{d+2} > 0. Again g ≥ c + e₊ + e₋. If m_1 > 0 then m_1 ≤ c−1, so that side has at most T(c−1+e₊) sites.
* Both m_1, m_{−1} > 0: |K| ≤ T(g−1) + T(c−1) ≤ 2T(g−1) = g(g−1).
* Exactly one of them > 0: |K| ≤ T(g−1) ≤ g(g−1).
* Both zero: K lies on one side, starts with cost at least 2, and |K| ≤ T(e₊−1) ≤ g(g−1).

In all cases g ≥ 1. ∎

## 3. Independent pairs in the rectangle

Now let Z ⊆ W_k and Z′ ⊆ W_{k+1} be sets of sites with no edge between them, and **γ = |W_{k+1}| − |Z| − |Z′|**. A set is **flat** if none of its components (as in Lemma 2) has sites on two opposite sides of the rectangle.

**Lemma 3.**
1. If Z is flat, γ ≥ ⌈√|Z|⌉.
2. If Z′ is flat, γ ≥ |W_{k+1}| − |W_k| + g′, with g′ = |N(Z′)| − |Z′| ≥ ⌈√|Z′|⌉. If Z′ is in a class without corners, |Z′| ≤ g′(g′−1).
3. If neither is flat, |Z| + |Z′| ≤ (ab−a)/2. The only exception is a odd, b even, with components of both sets joining the left side x = 0 to the right side x = a−1. Then |Z| + |Z′| ≤ (ab−a+1)/2.

*Proof.* **1 and 2.** A component of a flat set misses one side of each opposite pair, so it lies in a quadrant at the opposite corner and has the same neighbours there. Apply Lemma 2 and add up. For 1 use Z′ ⊆ W_{k+1} \ N(Z), for 2 use Z ⊆ W_k \ N(Z′).

**3.** Let K and K′ be components of Z and Z′ that touch opposite sides. The sets K ∪ N(K) and K′ ∪ N(K′) are connected and disjoint. In a planar grid a left–right connection meets every bottom–top connection, so K and K′ join the same pair of sides.

*(i) A 2×m block has at most m sites of Z ∪ Z′, with equality only if they form a whole class.* Each of the m rungs has at most one. If all have one, two consecutive rungs with sites of different classes would have them side by side.

*(ii) A block or line that meets both K ∪ N(K) and K′ ∪ N(K′) does not contain a whole class of its own sites in Z ∪ Z′.* Suppose it contains its whole class c, say the class of Z. All these sites are then in Z. A site of K′ in the block has a neighbour in the block, which is in Z. A site of N(K′) in the block is itself in Z and next to K′. Both are impossible.

Let the sides be left and right. Every column meets both sets, so two adjacent columns have at most b−1 sites of Z ∪ Z′.
* *a even:* at most (a/2)(b−1) = (ab−a)/2.
* *a odd:* pair all columns except one with even x. If b is even, that column has at most b/2, total (ab−a+1)/2. If b is odd, it has at most (b+1)/2, with equality only for its whole larger class, which (ii) excludes. The total is at most (a−1)(b−1)/2 + (b−1)/2 = (ab−a)/2.

Let the sides be bottom and top. The same count with rows gives (ab−b)/2 if b is even or both are odd, and (ab−b+1)/2 if b is odd and a even. Both are at most (ab−a)/2, since b > a in the last case. ∎

**Ball sizes.** Let L_j be the number of sites with x+y = j, b_k = L_k + L_{k−2} + …, and δ_k = b_{k+1} − b_k. So b_0 = 1, and b_k + b_{k−1} is the number of sites with x+y ≤ k. Let 0 ≤ k ≤ t−1. Then k+1 ≤ b−1, L_{k+1} = min(k+2, a) and δ_k = L_{k+1} − δ_{k−1}. This gives:
* For k ≤ a−2: b_k = ⌊(k+2)²/4⌋ and δ_k = ⌊(k+3)/2⌋. For k ≥ a−1: δ_k = a/2 if a is even. If a is odd, δ_k = (a+1)/2 for odd k and (a−1)/2 for even k.
* **(D1)** δ_k ≤ a/2 for even a. For odd a, δ_k ≤ (a−1)/2 for even k and δ_k ≤ (a+1)/2 for odd k.
* **(D2)** δ_k ≤ ⌈√b_k⌉. For k ≤ a−2 this is the formula. Later δ_k ≤ δ_{a−2} ≤ ⌈√b_{a−2}⌉ ≤ ⌈√b_k⌉.
* **(D3)** If a is odd, k even and g′(g′−1) ≥ b_k, then g′−1 ≥ δ_k. For k ≤ a−3, b_k = (k/2+1)², so g′ ≥ k/2+2 = δ_k+1. For k ≥ a−1, b_k ≥ b_{a−1} = ((a+1)/2)², so g′−1 ≥ (a+1)/2.

**Lemma 4.** Let 0 ≤ k ≤ t−1, |Z| ≥ b_k and |Z′| ≥ b_k. Then γ ≥ δ_k, with one exception: a odd, b even, k odd, δ_k = (a+1)/2 and γ = (a−1)/2. Call this case **cheap**. In the cheap case Z contains every site (x, b−1) with x even.

*Proof.* *ab even.* Both classes have ab/2 sites. If one set is flat, Lemma 3 and (D2) give γ ≥ ⌈√b_k⌉ ≥ δ_k. If neither is, γ ≥ a/2, or γ ≥ (a−1)/2 in the exceptional case of Lemma 3. For even a use (D1). For odd a without the exception, γ ≥ a/2 means γ ≥ (a+1)/2. In the exceptional case γ < δ_k is possible only as stated.

*ab odd, k even.* Now |W_{k+1}| = (ab−1)/2, and Z′ is in the class without corners. If Z is flat, use (D2). If Z′ is flat, γ ≥ g′−1 ≥ δ_k by (D3). If neither is, γ ≥ (a−1)/2 ≥ δ_k.

*ab odd, k odd.* |W_{k+1}| = (ab+1)/2. If one set is flat, γ ≥ ⌈√b_k⌉. If neither is, γ ≥ (a+1)/2 ≥ δ_k.

*Cheap case.* |Z| + |Z′| = (ab−a+1)/2, both joining left and right. Fix an even x. The other columns split into adjacent pairs with at most b−1 each, so column x has at least b/2, hence exactly one site from each of the pairs {0,1}, {2,3}, …, {b−2,b−1}. Once an odd y is chosen, all later choices are odd. For even x, the sites with odd y are in W_1 = W_k, the class of Z. So (x,b−1) ∈ Z, unless all choices are even. Then column x contains a whole class in Z′, against (ii). ∎

**Lemma 5.** Let a be odd, b even, and k even with 0 ≤ k ≤ t−2 and δ_{k+1} = (a+1)/2. Let |Z| ≥ b_k, |Z′| ≥ b_k, and suppose Z′ has no site in the row y = b−1. Then γ ≥ (a+1)/2.

*Proof.* Add a row y = b. The base a×(b+1) has both sides odd. Let Z⁺ be Z together with the (a+1)/2 sites (x,b), x even. They are in the class of Z, which is now the class of the corners. Since Z′ has no site in rows b−1 and b, Z⁺ and Z′ have no edge between them. The new row makes Z⁺ join left and right.
* *Z′ not flat.* Lemma 3 gives |Z⁺| + |Z′| ≤ (a(b+1)−a)/2 = ab/2.
* *Z′ flat.* Since k+1 is odd and δ_{k+1} = (a+1)/2, we have k ≥ a−3, so |Z′| ≥ b_{a−3} = ((a−1)/2)². With |Z′| ≤ g′(g′−1) this forces g′ ≥ (a+1)/2. Hence |Z⁺| + |Z′| ≤ (a(b+1)+1)/2 − g′ ≤ ab/2.

So |Z| + |Z′| ≤ ab/2 − (a+1)/2. ∎

## 4. Theorem A

**Theorem A.** Let 2 ≤ a ≤ b and n ≥ t. Then Q_n(V) has a tiling for every balanced V. For t ≥ 2 and n = t−1 some balanced V has none.

*Proof.* **n = t.** Take a chain as in (1). Let r_k = Σ_{j>k} |C_j| and z_k = |Z_k|. For k ≤ n−1 write y = |Y_{k+1}|.

*Fact.* r_k ≥ y + z_k − |W_1|. Indeed z_{j+1} + z_j = |Y_{j+1}| − |C_{j+1}| + z_j. For j = k this is y + z_k − |C_{k+1}|. For j > k it is at least z_j + z_{j−1} − |C_{j+1}|, since Z_{j−1} ⊆ Y_{j+1}. So z_n + z_{n−1} ≥ y + z_k − r_k, and the left side is at most |W_1|.

Let χ_k = 1 if z_k ≥ b_k, y ≤ |W_1| − b_k and y − z_k = δ_k − 1. Otherwise χ_k = 0.

*Claim.* r_k ≥ z_k − b_k + 1 − χ_k for 0 ≤ k ≤ t−1.

We use induction from k = t−1 down to 0.
* If z_k < b_k, the claim says nothing.
* If y > |W_1| − b_k, the Fact gives it.
* Otherwise let Z′ = W_{k+1} \ Y_{k+1}. There is no edge between Z_k and Z′, and |Z′| ≥ |W_1| − y ≥ b_k. Here γ = y − z_k. By Lemma 4, y − z_k ≥ δ_k − χ_k, and χ_k = 1 only in the cheap case.
  * *k = t−1.* We get z_k ≤ |W_1| − b_{t−1} − δ_{t−1} + χ_k = |W_1| − b_t + χ_k. Now b_t + b_{t−1} counts the sites with x+y ≤ t. Turning the rectangle by 180° maps the other sites into x+y ≤ a+b−3−t ≤ t−1. So b_t + b_{t−1} > ab/2 ≥ |W_1|, and z_k ≤ b_{t−1} − 1 + χ_k. Since r_k ≥ 0, the claim holds.
  * *k < t−1.* By induction r_k = y − z_{k+1} + r_{k+1} ≥ y − b_{k+1} + 1 − χ_{k+1}. If χ_{k+1} = 0, this is at least z_k + δ_k − χ_k − b_{k+1} + 1 = z_k − b_k + 1 − χ_k. If χ_{k+1} = 1, step k+1 is cheap, so k is even, χ_k = 0 and δ_{k+1} = (a+1)/2. By Lemma 4, Y_{k+1} ⊇ Z_{k+1} contains every (x,b−1) with x even. These are all sites of W_{k+1} in the last row, so Z′ has none there. Lemma 5 gives y − z_k ≥ (a+1)/2 ≥ δ_k + 1, and the claim follows.

At k = 0 the step is not cheap and b_0 = 1. So r_0 ≥ z_0, which is (1).

**n > t.** Suppose the statement holds at n−1, and let R = S \ V. Put verticals on floors n−1, n over R. The rest is Q_{n−1}(R), which is balanced.

**n = t−1.** At time t−1 the path from the corner (0,0) ∈ W_0 is at a site with x+y ≤ t−1. Since 2t < a+b, turning by 180° maps these sites to other sites. So at least |W_0| sites have x+y ≥ t. Let P consist of |W_0| of them. The corresponding balanced V has no tiling. ∎

**Checks, separate from the proof.**
* [cuts.py](../code/tileable/cuts.py) computes the smallest cut over all V at once, exactly. On 14 bases (2×3, 2×4, 2×5, 2×7, 2×8, 2×11, 3×3 to 3×7, 4×4, 4×5, 4×6) every balanced V has a tiling at n = t and n = t+1, and some V has none at n = t−1.
* [lemma4.py](../code/tileable/lemma4.py) tests Lemma 4, with the structure of the cheap case, on all sets Z on 17 bases up to 2×8, 3×7, 4×7 and 5×6. [lemma5.py](../code/tileable/lemma5.py) tests Lemma 5 on 3×4, 3×6, 3×8 and 5×6. Neither finds a violation.

## 5. Reduction to sparse sets

**Theorem B.** Let n ≥ t+1. Height n is good if and only if Q_{n−1}(R) is connected for every balanced R with no two adjacent sites.

*Proof.* If S \ V has no two adjacent sites, no horizontal domino fits on floor n. So all of S \ V carries verticals, and the tilings and moves of Q_n(V) are those of Q_{n−1}(S\V). This gives "only if".

For "if", we show that Q_n(V) is connected by induction on |S \ V|. If S \ V has no two adjacent sites, use the hypothesis with R = S \ V. Otherwise, for each edge d inside S \ V, let 𝒞_d be the set of tilings with d on floor n. Removing d gives the tilings of Q_n(V ∪ d), so 𝒞_d lies in one component. By Theorem A at height n−1 ≥ t, Q_{n−1}(S\V) has a tiling. Adding verticals over S \ V gives a tiling T₀ of Q_n(V) with an idle top floor (no horizontal domino on it).
* A tiling with an idle top floor has verticals over both ends of every such d. One flip leads to 𝒞_d.
* So T₀ is joined to every 𝒞_d, and all 𝒞_d lie in one component.
* Every tiling either has an idle top floor or lies in some 𝒞_d. ∎

**Remark.** Every region over the base whose column heights are all at least t−1 has a tiling if it is balanced: lower columns by verticals until all heights are t−1 or t.

The number of sets that Theorem B leaves at height t (`sparse.py`):

| Base | Balanced V | Balanced R with no two adjacent sites |
|---|---:|---:|
| 3×5 | 6,435 | 98 |
| 3×6 | 48,620 | 327 |
| 4×4 | 12,870 | 138 |
| 4×5 | 184,756 | 675 |
