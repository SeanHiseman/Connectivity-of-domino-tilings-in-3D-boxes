# How high a tiling with no moves can be

2026-12-22. Hand proofs, no outside review. Run the programs from `code/nomoves/`.

The base is a×b with 2 ≤ a ≤ b, with floors 1, …, n. As in [GOODHEIGHT](GOODHEIGHT.md), Q_n(V) is the a×b×n box without its top cells over V. |H_z| is the number of horizontal dominoes on floor z.

**Results.**
* **Theorem 1.** If a tiling of Q_n(V) has no flip and no trit, then n ≤ ⌈b/2⌉.
* **Corollary 4.** In such a tiling the number of horizontal dominoes is concave in the floor: |H_z| + |H_{z+2}| ≤ 2|H_{z+1}|.
* **Corollary 5.** In every tiling, the first ⌈b/2⌉+1 floors have a definite weighted surplus of dominoes in unit cubes, so a move is always available there.

*Prior work.* Counting dominoes in unit cubes is the method of Hartarsky, Lichev and Toninelli ([arXiv 2304.10930](https://arxiv.org/abs/2304.10930)), who prove that every tiling of a box has a flip or a trit. Added here are the weights, the open top and the height bound.

## 1. The cube identity

Take two consecutive floors over an a×b base (a, b ≥ 2). M is the set of sites with a vertical domino joining them. H_U and H_W are the sites whose lower or upper cell is not covered by a domino of the slab. The other cells lie in horizontal dominoes.

For a vertex v of the base grid (0 ≤ x ≤ a, 0 ≤ y ≤ b) let c(v) be the number of sites at v (4, 2 or 1), and d(v) the number of dominoes of the slab inside the cube formed by those sites on both floors. Let u be any real function on the vertices, and w(p) the mean of u over the four corners of the site p.

**Lemma 1.** 2w(M) − w(H_U) − w(H_W) = Σ_v u(v)(d(v) − c(v)/2) − Σ_e δ(e). The last sum runs over the horizontal dominoes e. If e points in direction s and its two sites share the side v₁v₂, then δ(e) = −¼ Σ_{i=1,2} (u(v_i+s) + u(v_i−s) − 2u(v_i)).

*Proof.* A vertical domino over p lies in the cubes at the four corners of p, and contributes 4w(p) to Σ u(v)d(v). A horizontal domino pp′ lies in the cubes at v₁ and v₂. By the definition of w, u(v₁) + u(v₂) = w(p) + w(p′) + δ. Every cell is in M, in a horizontal domino or uncovered, so the horizontal dominoes satisfy Σ (w(p) + w(p′)) = 2Σ_p w(p) − 2w(M) − w(H_U) − w(H_W). Finally 4Σ_p w(p) = Σ_v u(v)c(v). Combine. ∎

**Lemma 2.** If the slab has no flip and no trit, then d(v) ≤ 2, 1, 1 when c(v) = 4, 2, 1.

*Proof.* Two dominoes in a 1×2×2 block form a flip. Three or more disjoint dominoes in a 2×2×2 cube contain two parallel neighbours, or are three dominoes in three directions with two opposite cells free, which is a trit (all 53 cases are listed by [cube_cases.py](../code/nomoves/cube_cases.py)). ∎

**Corollary 3.** Let u ≥ 0 be concave along every row and every column. In a slab with no moves, 2w(M) − w(H_U) − w(H_W) ≤ ½ Σ u(corner)·(±1), with + if the corner site is in M and − if not. For u = 1: 2|M| − |H_U| − |H_W| ≤ (number of corners in M) − 2.

*Proof.* All δ(e) ≥ 0. By Lemma 2 only corners can give a positive term. ∎

**Corollary 4.** With no moves, |H_z| + |H_{z+2}| ≤ 2|H_{z+1}|.

*Proof.* Let U_z be the sites with a vertical domino on floors z, z+1. On the top floor n let U_n = V. Add Corollary 3 for the slabs z, z+1 and z+1, z+2. This gives |U_z| + |U_{z+1}| − |U_{z−1}| − |U_{z+2}| ≤ k_z + k_{z+1} − 4, with k_z the number of corners in U_z. A corner is not in both U_z and U_{z+1}, so the right side is at most 0. Since |H_z| = (ab − |U_{z−1}| − |U_z|)/2, the left side is |H_z| + |H_{z+2}| − 2|H_{z+1}|. ∎

*Slack.* The same count gives, for **any** tiling, 2|H_{z+1}| − |H_z| − |H_{z+2}| = ½ Σ (c(v)/2 − d(v)) over the cubes of the two slabs.

*Checks.* [cube_identity.py](../code/nomoves/cube_identity.py) tests the identity on 4,000 random slabs with random u, in exact fractions, and Corollary 3 on every slab without moves over 2×2 to 2×5 and 3×3.

## 2. Theorem 1: the height of a tiling with no moves

**Theorem 1.** Let 2 ≤ a ≤ b and k = ⌈b/2⌉. A tiling of Q_n(V) with no flip and no trit has n ≤ k.

*Plan.* Cutting a taller example after floor k+1 leaves a tiling of some Q_{k+1}(V′) with no moves. So assume n = k+1. We give weights L ≥ 0 to cubes and potentials P to cells, such that the potential of each domino is at most the total weight of the cubes around it. Lemma 2 bounds the total weight, and the total potential turns out to be larger by 2(a−1).

**Notation.** τ_s shifts a function on a line by s (half-integers allowed). S = τ_1 + τ_{−1} and B = τ_{1/2} + τ_{−1/2}. C_m = τ_{1−m} + τ_{3−m} + … + τ_{m−1} has m terms, C_0 = 0. K_j is the sum of τ_i over |i| ≤ j. I_{2m} is the sum of the 2m shifts −m+½, …, m−½. For real c, ε_c is the sum over all integers i of (point mass at c + 2bi) − (point mass at −c + 2bi). It is odd about 0 and about b. So ε_{−c} = −ε_c, ε_{b+c} = −ε_{b−c}, ε_0 = ε_b = 0. The operators above preserve this oddness. Directly from the definitions:

1. S C_m = C_{m+1} + C_{m−1} for m ≥ 1.
2. K_j = C_{j+1} + C_j. So K_J − K_{J−1} + … ± K_0 = C_{J+1}.
3. S K_j = K_{j+1} + K_{j−1} for j ≥ 1, and S K_0 = K_1 − K_0.
4. B C_m = I_{2m}. So B(C_{m+1} − C_m) = τ_{m+1/2} + τ_{−m−1/2}.
5. C_m ε_1 = ε_m and C_m ε_{b−1} = ε_{b−m} for m ≥ 1, because all other terms cancel in pairs.

**The weights.** Let r = 1 if b is odd and r = 2 if b is even, h = B^r ε_{b/2}, and m(x) = min(x, a−x). On the vertices, for levels z = 0, …, k, put

> L_z(x, ·) = K_{k−z} C_{m(x)} h.

On 0 < y < b, h is 1, 1 at y = k−1, k (b odd) or 1, 2, 1 at y = k−1, k, k+1 (b even). For z ≥ 1, L_z(v) is the weight of the cube at v between floors z and z+1. L_0(v) is the weight of the 2×2 square at v on floor 1.

**Step 1: L ≥ 0, and L = 0 at boundary vertices.** L vanishes for x = 0, a since C_0 = 0, and for y = 0, b by oddness. Let j = k−z and Φ = K_j C_m B^r applied to a point mass at 0. By 4, Φ is a convolution of symmetric intervals, so it is symmetric and does not increase with |t|. Its radius is ρ = j + m − ½ + (r−1)/2. Since j ≤ k and m ≤ a/2 ≤ b/2, we get ρ < b for b odd and ρ ≤ b for b even, with equality only for j = m = k. Let 0 ≤ y ≤ b and t = |y − b/2| ≤ b/2. Since ε_{b/2} is an alternating row of point masses at distance b, L_z(x, y) = Φ(t) − Φ(b−t), plus terms at distance at least b+t. These vanish unless t = 0 and ρ = b. Now b − t ≥ t gives L ≥ 0. In the exceptional case the value is Φ(0) − 2Φ(b) = 4k − 2 > 0.

So only full 2×2×2 cubes and full 2×2 squares carry weight. With no moves they contain at most 2 dominoes and 1 domino.

**The potentials.** Let s_z(p) be the sum of L_z over the four corners of p (1 ≤ z ≤ k). For the cell over p on floor z put P_{k+1}(p) = 0 and P_z(p) = s_z(p) − P_{z+1}(p). So P_z = s_z − s_{z+1} + … ± s_k. Put L_{k+1} = −L_k. By 3, S L_j = L_{j−1} + L_{j+1} for 1 ≤ j ≤ k, with S acting in y.

**Step 2: the potential of each domino is at most the total weight of the cubes and squares that contain it.**

*Vertical domino on floors z, z+1.* Both sides are s_z(p).

*Horizontal domino on floor k+1.* The potential is 0 and the weights are nonnegative.

*Domino pp′ in direction y on floor z ≤ k.* Let v, v′ be the ends of the common side. Then s_j(p) + s_j(p′) = Σ_{v,v′} (2L_j + S L_j) = Σ_{v,v′} [(L_{j−1} + L_j) + (L_j + L_{j+1})]. The alternating sum over j = z, …, k telescopes to Σ_{v,v′} (L_{z−1} + L_z), because L_k + L_{k+1} = 0. This is the weight around the domino, so equality holds.

*Domino pp′ in direction x on floor z ≤ k.* The common side has ends (x, y) and (x, y+1) with 1 ≤ x ≤ a−1. The computation is the same with L_j(x−1, ·) + L_j(x+1, ·) in place of S L_j. By 1 the two agree unless x is in the middle:
* a even, x = m = a/2: the difference S L_j − L_j(x−1, ·) − L_j(x+1, ·) is K_{k−j}(C_{m+1} − C_{m−1})h = K_{k−j}(τ_{a/2} + τ_{−a/2}) B^r ε_{b/2}.
* a odd, x = (a±1)/2, m = (a−1)/2: it is K_{k−j}(C_{m+1} − C_m)h = K_{k−j}(τ_{a/2} + τ_{−a/2}) B^{r−1} ε_{b/2}, by 4.

By 2 the potential equals the weight minus Σ D over the two ends, where D = C_{J+1}(τ_{a/2} + τ_{−a/2}) B^{r′} ε_{b/2}, J = k−z ≤ k−1 and r′ ∈ {0, 1, 2}. The sum over the two ends is (BD)(q) with q = y + ½. Put c = (b−a)/2, so 0 ≤ c < b/2. By 4, BD = B^{r′}W with W = I_{2J+2}(ε_c + ε_{b−c}).

*W ≥ 0 on [0, b].* W(q) counts the point masses, with sign, at distance at most J + ½ ≤ k − ½ ≤ b/2 from q (in the right class mod 1). The negative masses are at −c, b+c, −(b−c), 2b−c and translates by 2b. Since b − c > b/2, only −c and b+c can be that close to a point q in [0, b]. If −c is counted, so is +c, which is nearer to q. If b+c is counted, so is b−c. The classes agree because 2c is an integer. So W(q) ≥ 0.

*B^{r′}W ≥ 0 at q = ½, …, b−½.* For r′ = 0, 1 only values of W on [0, b] occur. For r′ = 2 the value is W(q−1) + 2W(q) + W(q+1). If q = ½, the first term is W(−½) = −W(½), and the sum is W(½) + W(3/2) ≥ 0. The end q = b − ½ is the same.

**Step 3: the gain.** Let ΣP be the sum over all cells of the box, and ΣL_z the sum over all vertices. Adding P_z + P_{z+1} = s_z over z = 1, …, k and over p gives 2ΣP − Σ_p P_1(p) = 4 Σ_{z≥1} ΣL_z. By 2, Σ_p P_1(p) = 4 Σ_x Σ_y C_k C_{m(x)} h. So

> ΣP − (2 Σ_{z≥1} ΣL_z + ΣL_0) = Σ_x Σ_{0<y<b} (2C_k − K_k) C_{m(x)} h = Σ_x Σ_{0<y<b} (C_k − C_{k+1}) C_{m(x)} h.

By 4, (C_{k+1} − C_k)h = (τ_{k+1/2} + τ_{−k−1/2}) B^{r−1} ε_{b/2}. For b odd, k + ½ = b/2 + 1, and this is ε_{b+1} + ε_{−1}. For b even, k + ½ = b/2 + ½, and it is ε_b + ε_{b+1} + ε_{−1} + ε_0. Both equal −ε_{b−1} − ε_1. By 5 the gain is Σ_x Σ_{0<y<b} (ε_m + ε_{b−m}) = 2 for each x = 1, …, a−1, so **2(a−1)** in total.

**End.** Uncovered cells are on floor k+1 and have potential 0. So ΣP is the sum of the potentials of the dominoes. By Step 2 it is at most the sum of L(cube)·(dominoes inside), which by Lemma 2 is at most 2 Σ_{z≥1} ΣL_z + ΣL_0. This contradicts Step 3. ∎

**Corollary 5 (any tiling, with moves).** In every tiling of Q_{k+1}(V), the sum over cubes and floor-1 squares of L·(dominoes inside − capacity) is at least 2(a−1), with capacity 2 or 1. So moves are always available in the first k+1 floors, with a definite total weight. This is sharp.

*Checks, separate from the proof.*
* [certificate.py](../code/nomoves/certificate.py): the weights in exact integers. No failure on all 1,035 bases with b ≤ 46.
* [second_check.py](../code/nomoves/second_check.py), separate code: the same on all 325 bases with b ≤ 26, with gain exactly 2(a−1).
* [tilings.py](../code/nomoves/tilings.py), separate code with the weights built from the recursion: Corollary 5 on random tilings with moves. No violation, and the bound is attained. Also the steps of the proof as identities of sequences.
