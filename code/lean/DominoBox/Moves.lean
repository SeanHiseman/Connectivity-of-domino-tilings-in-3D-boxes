import DominoBox.Slab

/-! # `meet`, `birth` and `step` -/

namespace DominoBox

lemma flip_vals (T : Cell → Dir) (c : Cell) {d e : Dir} (hde : d.perp e = true) :
    flipFn T c d e c = e ∧ flipFn T c d e (c + d.vec) = e ∧
    flipFn T c d e (c + e.vec) = e.opp ∧ flipFn T c d e (c + e.vec + d.vec) = e.opp ∧
    ∀ x, x ≠ c → x ≠ c + d.vec → x ≠ c + e.vec → x ≠ c + e.vec + d.vec →
      flipFn T c d e x = T x := by
  have e1 : c + d.vec ≠ c := by cases d <;> simp [Dir.vec]
  have e2 : c + e.vec ≠ c := by cases e <;> simp [Dir.vec]
  have e3 : c + e.vec + d.vec ≠ c := by
    revert hde; cases d <;> cases e <;> simp [Dir.vec, Dir.perp, Dir.opp, add_assoc]
  have e4 : c + e.vec ≠ c + d.vec := by
    revert hde; cases d <;> cases e <;> simp [Dir.vec, Dir.perp, Dir.opp]
  have e5 : c + e.vec + d.vec ≠ c + d.vec := by
    rw [add_assoc]; cases d <;> cases e <;> simp [Dir.vec]
  have e6 : c + e.vec + d.vec ≠ c + e.vec := by cases d <;> simp [Dir.vec]
  refine ⟨by simp [flipFn], by simp [flipFn], by simp [flipFn, e2, e4],
    by simp [flipFn, e3, e5, e6], fun x h1 h2 h3 h4 => by simp [flipFn, h1, h2, h3, h4]⟩

lemma trit_vals (T : Cell → Dir) (c : Cell) {d e f : Dir} (hde : d.perp e = true)
    (hef : e.perp f = true) (hfd : f.perp d = true) :
    tritFn T c d e f (c + d.vec) = f ∧ tritFn T c d e f (c + e.vec) = d ∧
    tritFn T c d e f (c + f.vec) = e ∧ tritFn T c d e f (c + d.vec + e.vec) = d.opp ∧
    tritFn T c d e f (c + e.vec + f.vec) = e.opp ∧
    tritFn T c d e f (c + f.vec + d.vec) = f.opp ∧
    ∀ x, x ≠ c + d.vec → x ≠ c + e.vec → x ≠ c + f.vec → x ≠ c + d.vec + e.vec →
      x ≠ c + e.vec + f.vec → x ≠ c + f.vec + d.vec → tritFn T c d e f x = T x := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15⟩ :=
    trit_ne d e f hde hef hfd
  refine ⟨by simp [tritFn], by simp [tritFn, n1], by simp [tritFn, n2, n3], ?_, ?_, ?_,
    fun x h1 h2 h3 h4 h5 h6 => by simp [tritFn, h1, h2, h3, h4, h5, h6]⟩
  · simp only [tritFn, add_assoc, add_right_inj, n4, n5, n6, if_true, if_false]
  · simp only [tritFn, add_assoc, add_right_inj, n7, n8, n9, n10, if_true, if_false]
  · simp only [tritFn, add_assoc, add_right_inj, n11, n12, n13, n14, n15, if_true, if_false]

lemma hor_perp_U {d : Dir} (h : d.hor = true) : Dir.U.perp d = true ∧ d.perp .U = true := by
  revert h; cases d <;> decide
lemma hor_opp {d : Dir} (h : d.hor = true) : d.opp.hor = true := by
  revert h; cases d <;> decide
lemma hor_ne {d : Dir} (h : d.hor = true) : d ≠ .U ∧ d ≠ .D := by
  revert h; cases d <;> decide
lemma sh_opp (d : Dir) : d.opp.sh = - d.sh := by cases d <;> rfl
lemma sh_ne {d : Dir} (h : d.hor = true) : d.sh ≠ 0 := by revert h; cases d <;> decide
lemma perp_symm {d e : Dir} (h : d.perp e = true) : e.perp d = true := by
  revert h; cases d <;> cases e <;> decide
lemma perp_opp {d e : Dir} (h : d.perp e = true) : d.opp.perp e = true := by
  revert h; cases d <;> cases e <;> decide

/-- a flip and its inverse -/
lemma flip_move {a b n : ℕ} {T : Cell → Dir} (hT : Valid a b n T) {c : Cell} {d e : Dir}
    (hde : d.perp e = true) (hc : InB a b n c) (hce : InB a b n (c + e.vec)) (h1 : T c = d)
    (h2 : T (c + e.vec) = d) :
    Valid a b n (flipFn T c d e) ∧ Reach a b n T (flipFn T c d e) := by
  obtain ⟨hV, hJ⟩ := flip_move1 hT hde hc hce h1 h2
  obtain ⟨v1, v2, v3, v4, v5⟩ := flip_vals T c hde
  have hed : e.perp d = true := perp_symm hde
  have hcd : InB a b n (c + d.vec) := by have := hT.inb c hc; rwa [h1] at this
  have s1 := hT.symm c hc
  have s2 := hT.symm _ hce
  rw [h1] at s1; rw [h2] at s2
  obtain ⟨-, hJ'⟩ := flip_move1 hV hed hc hcd v1 v2
  obtain ⟨w1, w2, w3, w4, w5⟩ := flip_vals (flipFn T c d e) c hed
  have back : flipFn (flipFn T c d e) c e d = T := by
    funext x
    by_cases k1 : x = c
    · rw [k1, w1, h1]
    by_cases k2 : x = c + d.vec
    · rw [k2, w3, s1]
    by_cases k3 : x = c + e.vec
    · rw [k3, w2, h2]
    by_cases k4 : x = c + e.vec + d.vec
    · rw [k4, s2, add_right_comm, w4]
    rw [w5 x k1 k3 k2 (by rwa [add_right_comm]), v5 x k1 k2 k3 k4]
  rw [back] at hJ'
  exact ⟨hV, hJ, hJ'⟩

/-- a trit and its inverse -/
lemma trit_move {a b n : ℕ} {T : Cell → Dir} (hT : Valid a b n T) {c : Cell} {d e f : Dir}
    (hde : d.perp e = true) (hef : e.perp f = true) (hfd : f.perp d = true)
    (hd : InB a b n (c + d.vec)) (he : InB a b n (c + e.vec)) (hf : InB a b n (c + f.vec))
    (h1 : T (c + d.vec) = e) (h2 : T (c + e.vec) = f) (h3 : T (c + f.vec) = d) :
    Valid a b n (tritFn T c d e f) ∧ Reach a b n T (tritFn T c d e f) := by
  obtain ⟨hV, hJ⟩ := trit_move1 hT hde hef hfd hd he hf h1 h2 h3
  obtain ⟨v1, v2, v3, v4, v5, v6, v7⟩ := trit_vals T c hde hef hfd
  have s1 := hT.symm _ hd
  have s2 := hT.symm _ he
  have s3 := hT.symm _ hf
  rw [h1] at s1; rw [h2] at s2; rw [h3] at s3
  have g1 := perp_symm hde
  have g2 := perp_symm hfd
  have g3 := perp_symm hef
  obtain ⟨-, hJ'⟩ := trit_move1 hV g1 g2 g3 he hd hf v2 v1 v3
  obtain ⟨w1, w2, w3, w4, w5, w6, w7⟩ := trit_vals (tritFn T c d e f) c g1 g2 g3
  have back : tritFn (tritFn T c d e f) c e d f = T := by
    funext x
    by_cases k1 : x = c + d.vec
    · rw [k1, w2, h1]
    by_cases k2 : x = c + e.vec
    · rw [k2, w1, h2]
    by_cases k3 : x = c + f.vec
    · rw [k3, w3, h3]
    by_cases k4 : x = c + d.vec + e.vec
    · rw [k4, s1, add_right_comm, w4]
    by_cases k5 : x = c + e.vec + f.vec
    · rw [k5, s2, add_right_comm, w6]
    by_cases k6 : x = c + f.vec + d.vec
    · rw [k6, s3, add_right_comm, w5]
    rw [w7 x k2 k1 k3 (by rwa [add_right_comm]) (by rwa [add_right_comm]) (by rwa [add_right_comm]),
      v7 x k1 k2 k3 k4 k5 k6]
  rw [back] at hJ'
  exact ⟨hV, hJ, hJ'⟩

/-- result of some moves in the slab: reachable, changed only near `l`, with verticals `P` -/
structure Res (a b n : ℕ) (z : ℤ) (l : List Site) (T T' : Cell → Dir) (P : Site → Prop) :
    Prop where
  valid : Valid a b n T'
  reach : Reach a b n T T'
  fr : Fr z l T T'
  vert : ∀ s, Vert T' z s ↔ P s

section
variable {a b n : ℕ} {T : Cell → Dir} {z : ℤ}

/-- two neighbouring verticals become two horizontal dominoes -/
lemma meet (hT : Valid a b n T) (hz : 0 ≤ z) (hn : z + 1 < n) {l : List Site} {t : Site} {d : Dir}
    (hd : d.hor = true) (ht : InR a b t) (ht' : InR a b (t + d.sh))
    (hl : t ∈ l) (hl' : t + d.sh ∈ l) (h1 : Vert T z t) (h2 : Vert T z (t + d.sh)) :
    ∃ T', Res a b n z l T T' (fun s => Vert T z s ∧ s ≠ t ∧ s ≠ t + d.sh) ∧
      T' (cell t z) = d ∧ T' (cell t (z + 1)) = d := by
  have hp := (hor_perp_U hd).1
  obtain ⟨hV, hR⟩ := flip_move (c := cell t z) hT hp (inB_cell.2 ⟨ht, hz, by omega⟩)
    (by rw [cell_add hd]; exact inB_cell.2 ⟨ht', hz, by omega⟩) h1 (by rw [cell_add hd]; exact h2)
  obtain ⟨v1, v2, v3, v4, v5⟩ := flip_vals T (cell t z) hp
  rw [cell_U] at v2
  rw [cell_add hd] at v3
  rw [cell_add hd, cell_U] at v4
  have v5' : ∀ s i, ¬ ((s = t ∨ s = t + d.sh) ∧ (i = z ∨ i = z + 1)) →
      flipFn T (cell t z) .U d (cell s i) = T (cell s i) := by
    intro s i h
    apply v5 <;> intro h0 <;> apply h <;> simp only [cell_U, cell_add hd, cell_inj] at h0 <;>
      simp only [h0, true_or, or_true, and_self]
  refine ⟨_, ⟨hV, hR, ⟨fun s i h3 h4 => v5' s i (fun h => h.2.elim h3 h4), fun s i h3 h4 => v5' s i ?_⟩,
    fun s => ?_⟩, v1, v2⟩
  · rintro ⟨rfl | rfl, -⟩
    exacts [h3 hl, h3 hl']
  · by_cases h3 : s = t
    · subst h3; simp [Vert, v1, (hor_ne hd).1]
    · by_cases h4 : s = t + d.sh
      · subst h4; simp [Vert, v3, (hor_ne (hor_opp hd)).1]
      · simp only [Vert]; rw [v5' s z (fun h => h.1.elim h3 h4)]
        exact ⟨fun h => ⟨h, h3, h4⟩, fun h => h.1⟩

/-- a stack of two dominoes becomes two verticals -/
lemma unstack (hT : Valid a b n T) (hz : 0 ≤ z) (hn : z + 1 < n) {l : List Site} {t : Site}
    {d : Dir} (hd : d.hor = true) (ht : InR a b t) (ht' : InR a b (t + d.sh))
    (hl : t ∈ l ∨ t + d.sh ∈ l) (h1 : T (cell t z) = d) (h2 : T (cell t (z + 1)) = d) :
    ∃ T', Res a b n z l T T' (fun s => Vert T z s ∨ s = t ∨ s = t + d.sh) ∧
      ∀ s i, ¬ ((s = t ∨ s = t + d.sh) ∧ (i = z ∨ i = z + 1)) → T' (cell s i) = T (cell s i) := by
  have hp := (hor_perp_U hd).2
  obtain ⟨hV, hR⟩ := flip_move (c := cell t z) hT hp (inB_cell.2 ⟨ht, hz, by omega⟩)
    (by rw [cell_U]; exact inB_cell.2 ⟨ht, by omega, hn⟩) h1 (by rw [cell_U]; exact h2)
  obtain ⟨v1, v2, v3, v4, v5⟩ := flip_vals T (cell t z) hp
  rw [cell_add hd] at v2
  rw [cell_U] at v3
  rw [cell_U, cell_add hd] at v4
  have v5' : ∀ s i, ¬ ((s = t ∨ s = t + d.sh) ∧ (i = z ∨ i = z + 1)) →
      flipFn T (cell t z) d .U (cell s i) = T (cell s i) := by
    intro s i h
    apply v5 <;> intro h0 <;> apply h <;> simp only [cell_U, cell_add hd, cell_inj] at h0 <;>
      simp only [h0, true_or, or_true, and_self]
  have p1 := (partner hT ⟨hz, by omega⟩ ht (by rw [h1]; exact hd)).2
  have p2 := (partner hT ⟨by omega, hn⟩ ht (by rw [h2]; exact hd)).2
  rw [h1] at p1; rw [h2] at p2
  have back : t + d.sh + d.opp.sh = t := by rw [sh_opp]; abel
  refine ⟨_, ⟨hV, hR, ⟨fun s i h3 h4 => v5' s i (fun h => h.2.elim h3 h4), fun s i h3 h4 => v5' s i ?_⟩,
    fun s => ?_⟩, v5'⟩
  · rintro ⟨rfl | rfl, rfl | rfl⟩
    · rw [h1] at h4; exact hl.elim h3 h4
    · rw [h2] at h4; exact hl.elim h3 h4
    · rw [p1, back] at h4; exact hl.elim h4 h3
    · rw [p2, back] at h4; exact hl.elim h4 h3
  · by_cases h3 : s = t
    · subst h3; simp [Vert, v1]
    · by_cases h4 : s = t + d.sh
      · subst h4; simp [Vert, v2]
      · simp only [Vert]; rw [v5' s z (fun h => h.1.elim h3 h4)]; simp [h3, h4]

/-- a flip inside one floor: `t` and `t + d` both point to `e`, afterwards they are joined -/
lemma turnFloor (hT : Valid a b n T) {i : ℤ} (hi : 0 ≤ i ∧ i < n) (hiz : i = z ∨ i = z + 1)
    {l : List Site} {t : Site} {d e : Dir}
    (hd : d.hor = true) (he : e.hor = true) (hp : e.perp d = true)
    (ht : InR a b t) (ht' : InR a b (t + d.sh))
    (hl : t ∈ l) (hl' : t + d.sh ∈ l)
    (h1 : T (cell t i) = e) (h2 : T (cell (t + d.sh) i) = e) :
    ∃ T', Res a b n z l T T' (Vert T z) ∧ T' (cell t i) = d ∧ T' (cell (t + d.sh) i) = d.opp ∧
      ∀ s j, j ≠ i → T' (cell s j) = T (cell s j) := by
  obtain ⟨hV, hR⟩ := flip_move (c := cell t i) hT hp (inB_cell.2 ⟨ht, hi⟩)
    (by rw [cell_add hd]; exact inB_cell.2 ⟨ht', hi⟩) h1 (by rw [cell_add hd]; exact h2)
  obtain ⟨v1, v2, v3, v4, v5⟩ := flip_vals T (cell t i) hp
  rw [cell_add he] at v2
  rw [cell_add hd] at v3
  rw [cell_add hd, cell_add he] at v4
  have v5' : ∀ s j, ¬ ((s = t ∨ s = t + d.sh ∨ s = t + e.sh ∨ s = t + d.sh + e.sh) ∧ j = i) →
      flipFn T (cell t i) e d (cell s j) = T (cell s j) := by
    intro s j h
    apply v5 <;> intro h0 <;> apply h <;> simp only [cell_add he, cell_add hd, cell_inj] at h0 <;>
      simp only [h0, true_or, or_true, and_self]
  have p1 := (partner hT hi ht (by rw [h1]; exact he)).2
  have p2 := (partner hT hi ht' (by rw [h2]; exact he)).2
  rw [h1] at p1; rw [h2] at p2
  have back (s : Site) : s + e.sh + e.opp.sh = s := by rw [sh_opp]; abel
  refine ⟨_, ⟨hV, hR, ⟨fun s j h3 h4 => v5' s j ?_, fun s j h3 h4 => v5' s j ?_⟩, fun s => ?_⟩,
    v1, v3, fun s j hj => v5' s j (fun h => hj h.2)⟩
  · rintro ⟨-, rfl⟩; exact hiz.elim h3 h4
  · rintro ⟨rfl | rfl | rfl | rfl, rfl⟩
    · exact h3 hl
    · exact h3 hl'
    · rw [p1, back] at h4; exact h4 hl
    · rw [p2, back] at h4; exact h4 hl'
  · by_cases hj : z = i
    · subst hj
      have a1 := (hor_ne hd).1
      have a2 := (hor_ne (hor_opp hd)).1
      have a3 := (hor_ne he).1
      have a4 := (hor_ne (hor_opp he)).1
      by_cases q1 : s = t
      · subst q1; simp [Vert, v1, h1, a1, a3]
      by_cases q2 : s = t + d.sh
      · subst q2; simp [Vert, v3, h2, a2, a3]
      by_cases q3 : s = t + e.sh
      · subst q3; simp [Vert, v2, p1, a1, a4]
      by_cases q4 : s = t + d.sh + e.sh
      · subst q4; simp [Vert, v4, p2, a2, a4]
      simp only [Vert]; rw [v5' s z (fun h => h.1.elim q1 (·.elim q2 (·.elim q3 q4)))]
    · simp only [Vert]; rw [v5' s z (fun h => hj h.2)]

end
end DominoBox
