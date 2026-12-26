import DominoBox.Moves

/-!
# Tilings without vertical dominoes

In a box with even side `a` every tiling without vertical dominoes is joined by flips to the one
whose dominoes all have direction `x`. This is the case of rectangles (Thurston), done by a direct
induction: two dominoes in direction `y` side by side, with only `x`-dominoes between them, can be
brought together and turned.
-/

namespace DominoBox

/-- A closed row segment covered by `x`-dominoes has even length. -/
lemma seg_even (f : ℤ → Dir) : ∀ (g : ℕ) (l r : ℤ), r - l = g + 1 →
    (∀ x, l < x → x < r → (f x = .E ∧ x + 1 < r ∧ f (x + 1) = .W) ∨
      (f x = .W ∧ l < x - 1 ∧ f (x - 1) = .E)) → g % 2 = 0
  | 0, _, _, _, _ => rfl
  | 1, l, r, h, hx => by
    exfalso
    rcases hx (l + 1) (by omega) (by omega) with ⟨-, h1, -⟩ | ⟨-, h1, -⟩ <;> omega
  | g + 2, l, r, h, hx => by
    have h1 : f (l + 1) = .E ∧ f (l + 2) = .W := by
      rcases hx (l + 1) (by omega) (by omega) with ⟨h1, -, h2⟩ | ⟨-, h1, -⟩
      · exact ⟨h1, by rw [← h2]; congr 1; ring⟩
      · omega
    have := seg_even f g (l + 2) r (by push_cast at h ⊢; omega) (by
      intro x h2 h3
      rcases hx x (by omega) h3 with h4 | ⟨h4, h5, h6⟩
      · exact Or.inl h4
      · refine Or.inr ⟨h4, ?_, h6⟩
        by_contra h7
        have : x - 1 = l + 2 := by omega
        rw [this, h1.2] at h6; simp at h6)
    omega

/-- In a closed row segment of even length with some `S` there are two consecutive ones. -/
lemma seg_pair (f : ℤ → Dir) (l r : ℤ) (hlr : (r - l) % 2 = 1)
    (hx : ∀ x, l < x → x < r → (f x = .E ∧ x + 1 < r ∧ f (x + 1) = .W) ∨
      (f x = .W ∧ l < x - 1 ∧ f (x - 1) = .E) ∨ f x = .S)
    (hs : ∃ x, l < x ∧ x < r ∧ f x = .S) :
    ∃ x1 x2, l < x1 ∧ x1 < x2 ∧ x2 < r ∧ f x1 = .S ∧ f x2 = .S ∧
      ∀ x, x1 < x → x < x2 → f x ≠ .S := by
  classical
  -- the first `S` after a given place
  have first : ∀ m, (∃ x, m < x ∧ x < r ∧ f x = .S) →
      ∃ x, m < x ∧ x < r ∧ f x = .S ∧ ∀ y, m < y → y < x → f y ≠ .S := by
    rintro m ⟨x, h1, h2, h3⟩
    have h : ∃ k : ℕ, m + 1 + k < r ∧ f (m + 1 + k) = .S :=
      ⟨(x - m - 1).toNat, by rw [Int.toNat_of_nonneg (by omega)]; constructor
                             · omega
                             · rw [← h3]; congr 1; ring⟩
    refine ⟨m + 1 + Nat.find h, by omega, (Nat.find_spec h).1, (Nat.find_spec h).2, ?_⟩
    intro y h4 h5 h6
    have h7 := (Nat.find_spec h).1
    have := Nat.find_min h (m := (y - m - 1).toNat) (by omega)
    apply this
    rw [Int.toNat_of_nonneg (by omega)]
    have e : m + 1 + (y - m - 1) = y := by ring
    rw [e]; exact ⟨by omega, h6⟩
  obtain ⟨x1, h1, h2, h3, h4⟩ := first l hs
  have p1 := seg_even f (x1 - l - 1).toNat l x1 (by omega) (by
    intro x h5 h6
    rcases hx x h5 (by omega) with ⟨h7, h8, h9⟩ | h7 | h7
    · refine Or.inl ⟨h7, ?_, h9⟩
      by_contra h10
      have : x + 1 = x1 := by omega
      rw [this, h3] at h9; simp at h9
    · exact Or.inr h7
    · exact absurd h7 (h4 x h5 h6))
  by_cases hs2 : ∃ x, x1 < x ∧ x < r ∧ f x = .S
  · obtain ⟨x2, k1, k2, k3, k4⟩ := first x1 hs2
    exact ⟨x1, x2, h1, k1, k2, h3, k3, k4⟩
  · exfalso
    have p2 := seg_even f (r - x1 - 1).toNat x1 r (by omega) (by
      intro x h5 h6
      rcases hx x (by omega) h6 with h7 | ⟨h7, h8, h9⟩ | h7
      · exact Or.inl h7
      · refine Or.inr ⟨h7, ?_, h9⟩
        by_contra h10
        have : x - 1 = x1 := by omega
        rw [this, h3] at h9; simp at h9
      · exact absurd ⟨x, h5, h6, h7⟩ hs2)
    omega

def Flat (a b n : ℤ) (T : Cell → Dir) : Prop := ∀ c, InB a b n c → T c ≠ .U ∧ T c ≠ .D

/-- number of `y`-dominoes -/
def cntN (a b n : ℕ) (T : Cell → Dir) : ℤ := ∑ c ∈ box a b n, if T c = .N then 1 else 0

section
variable {a b n : ℕ} {T : Cell → Dir}

lemma rowE (hT : Valid a b n T) {x y z : ℤ} (h : InB a b n (x, y, z)) (e : T (x, y, z) = .E) :
    InB a b n (x + 1, y, z) ∧ T (x + 1, y, z) = .W := by
  have h1 := hT.inb _ h; have h2 := hT.symm _ h
  rw [e] at h1 h2; simpa [Dir.vec, Dir.opp] using And.intro h1 h2
lemma rowW (hT : Valid a b n T) {x y z : ℤ} (h : InB a b n (x, y, z)) (e : T (x, y, z) = .W) :
    InB a b n (x - 1, y, z) ∧ T (x - 1, y, z) = .E := by
  have h1 := hT.inb _ h; have h2 := hT.symm _ h
  rw [e] at h1 h2; simpa [Dir.vec, Dir.opp, ← sub_eq_add_neg] using And.intro h1 h2
lemma rowN (hT : Valid a b n T) {x y z : ℤ} (h : InB a b n (x, y, z)) (e : T (x, y, z) = .N) :
    InB a b n (x, y + 1, z) ∧ T (x, y + 1, z) = .S := by
  have h1 := hT.inb _ h; have h2 := hT.symm _ h
  rw [e] at h1 h2; simpa [Dir.vec, Dir.opp] using And.intro h1 h2
lemma rowS (hT : Valid a b n T) {x y z : ℤ} (h : InB a b n (x, y, z)) (e : T (x, y, z) = .S) :
    InB a b n (x, y - 1, z) ∧ T (x, y - 1, z) = .N := by
  have h1 := hT.inb _ h; have h2 := hT.symm _ h
  rw [e] at h1 h2; simpa [Dir.vec, Dir.opp, ← sub_eq_add_neg] using And.intro h1 h2

/-- two neighbouring `y`-dominoes are turned -/
lemma turnN (hT : Valid a b n T) (hF : Flat a b n T) {x y z : ℤ} (h1 : InB a b n (x, y, z))
    (h2 : InB a b n (x + 1, y, z)) (e1 : T (x, y, z) = .N) (e2 : T (x + 1, y, z) = .N) :
    ∃ T', Valid a b n T' ∧ Flat a b n T' ∧ Reach a b n T T' ∧ cntN a b n T' = cntN a b n T - 2 ∧
      ∀ x' y' z', ¬ (x ≤ x' ∧ x' ≤ x + 1) → T' (x', y', z') = T (x', y', z') := by
  have a1 : ((x, y, z) : Cell) + Dir.E.vec = (x + 1, y, z) := by simp [Dir.vec]
  have a2 : ((x, y, z) : Cell) + Dir.N.vec = (x, y + 1, z) := by simp [Dir.vec]
  have a3 : ((x + 1, y, z) : Cell) + Dir.N.vec = (x + 1, y + 1, z) := by simp [Dir.vec]
  obtain ⟨hV, hR⟩ := flip_move (c := (x, y, z)) (d := .N) (e := .E) hT rfl h1 (by rw [a1]; exact h2)
    e1 (by rw [a1]; exact e2)
  obtain ⟨v1, v2, v3, v4, v5⟩ := flip_vals T (x, y, z) (d := .N) (e := .E) rfl
  rw [a2] at v2; rw [a1] at v3; rw [a1, a3] at v4; rw [a1, a2, a3] at v5
  have s1 := (rowN hT h1 e1).2
  have s2 := (rowN hT h2 e2).2
  refine ⟨_, hV, fun c hc => ?_, hR, ?_, fun x' y' z' h => v5 _ ?_ ?_ ?_ ?_⟩
  · by_cases k1 : c = (x, y, z)
    · subst k1; rw [v1]; simp
    by_cases k2 : c = (x, y + 1, z)
    · subst k2; rw [v2]; simp
    by_cases k3 : c = (x + 1, y, z)
    · subst k3; rw [v3]; simp [Dir.opp]
    by_cases k4 : c = (x + 1, y + 1, z)
    · subst k4; rw [v4]; simp [Dir.opp]
    rw [v5 c k1 k2 k3 k4]; exact hF c hc
  · have e : ∀ c, (if flipFn T (x, y, z) .N .E c = .N then (1 : ℤ) else 0) =
        (if T c = .N then 1 else 0) - (if c = (x, y, z) then 1 else 0) -
          (if c = (x + 1, y, z) then 1 else 0) := by
      intro c
      by_cases k1 : c = (x, y, z)
      · subst k1; rw [v1, e1]; simp
      by_cases k2 : c = (x, y + 1, z)
      · subst k2; rw [v2, s1]; simp
      by_cases k3 : c = (x + 1, y, z)
      · subst k3; rw [v3, e2]; simp [Dir.opp]
      by_cases k4 : c = (x + 1, y + 1, z)
      · subst k4; rw [v4, s2]; simp [Dir.opp]
      rw [v5 c k1 k2 k3 k4]; simp [k1, k3]
    unfold cntN
    rw [Finset.sum_congr rfl fun c _ => e c, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (mem_box.2 h1), if_pos (mem_box.2 h2)]
    ring
  all_goals (intro h'; simp only [Prod.mk.injEq] at h'; omega)

/-- two parallel `x`-dominoes are turned -/
lemma turnE (hT : Valid a b n T) (hF : Flat a b n T) {x y z : ℤ} (h1 : InB a b n (x, y, z))
    (h2 : InB a b n (x, y + 1, z)) (e1 : T (x, y, z) = .E) (e2 : T (x, y + 1, z) = .E) :
    ∃ T', Valid a b n T' ∧ Flat a b n T' ∧ Reach a b n T T' ∧ cntN a b n T' = cntN a b n T + 2 ∧
      T' (x, y, z) = .N ∧ T' (x + 1, y, z) = .N ∧
      ∀ x' y' z', ¬ (x ≤ x' ∧ x' ≤ x + 1) → T' (x', y', z') = T (x', y', z') := by
  have a1 : ((x, y, z) : Cell) + Dir.E.vec = (x + 1, y, z) := by simp [Dir.vec]
  have a2 : ((x, y, z) : Cell) + Dir.N.vec = (x, y + 1, z) := by simp [Dir.vec]
  have a3 : ((x, y + 1, z) : Cell) + Dir.E.vec = (x + 1, y + 1, z) := by simp [Dir.vec]
  obtain ⟨hV, hR⟩ := flip_move (c := (x, y, z)) (d := .E) (e := .N) hT rfl h1 (by rw [a2]; exact h2)
    e1 (by rw [a2]; exact e2)
  obtain ⟨v1, v2, v3, v4, v5⟩ := flip_vals T (x, y, z) (d := .E) (e := .N) rfl
  rw [a1] at v2; rw [a2] at v3; rw [a2, a3] at v4; rw [a1, a2, a3] at v5
  obtain ⟨i1, s1⟩ := rowE hT h1 e1
  obtain ⟨-, s2⟩ := rowE hT h2 e2
  refine ⟨_, hV, fun c hc => ?_, hR, ?_, v1, v2, fun x' y' z' h => v5 _ ?_ ?_ ?_ ?_⟩
  · by_cases k1 : c = (x, y, z)
    · subst k1; rw [v1]; simp
    by_cases k2 : c = (x + 1, y, z)
    · subst k2; rw [v2]; simp
    by_cases k3 : c = (x, y + 1, z)
    · subst k3; rw [v3]; simp [Dir.opp]
    by_cases k4 : c = (x + 1, y + 1, z)
    · subst k4; rw [v4]; simp [Dir.opp]
    rw [v5 c k1 k2 k3 k4]; exact hF c hc
  · have e : ∀ c, (if flipFn T (x, y, z) .E .N c = .N then (1 : ℤ) else 0) =
        (if T c = .N then 1 else 0) + (if c = (x, y, z) then 1 else 0) +
          (if c = (x + 1, y, z) then 1 else 0) := by
      intro c
      by_cases k1 : c = (x, y, z)
      · subst k1; rw [v1, e1]; simp
      by_cases k2 : c = (x + 1, y, z)
      · subst k2; rw [v2, s1]; simp
      by_cases k3 : c = (x, y + 1, z)
      · subst k3; rw [v3, e2]; simp [Dir.opp]
      by_cases k4 : c = (x + 1, y + 1, z)
      · subst k4; rw [v4, s2]; simp [Dir.opp]
      rw [v5 c k1 k2 k3 k4]; simp [k1, k2]
    unfold cntN
    rw [Finset.sum_congr rfl fun c _ => e c, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (mem_box.2 h1), if_pos (mem_box.2 i1)]
    ring
  all_goals (intro h'; simp only [Prod.mk.injEq] at h'; omega)

/-- Two `y`-dominoes with only `x`-dominoes between them can be brought together and turned. -/
lemma collapse : ∀ (g : ℕ) (T : Cell → Dir) (x1 x2 y z : ℤ), Valid a b n T → Flat a b n T →
    x2 - x1 = g + 1 → InB a b n (x1, y, z) → InB a b n (x2, y, z) →
    T (x1, y, z) = .N → T (x2, y, z) = .N →
    (∀ x, x1 < x → x < x2 → (T (x, y, z) = .E ∨ T (x, y, z) = .W) ∧
      (T (x, y + 1, z) = .E ∨ T (x, y + 1, z) = .W)) →
    ∃ T', Valid a b n T' ∧ Flat a b n T' ∧ Reach a b n T T' ∧ cntN a b n T' = cntN a b n T - 2
  | 0, T, x1, x2, y, z, hT, hF, hg, i1, i2, e1, e2, _ => by
    have : x2 = x1 + 1 := by push_cast at hg; omega
    subst this
    obtain ⟨T', h1, h2, h3, h4, -⟩ := turnN hT hF i1 i2 e1 e2
    exact ⟨T', h1, h2, h3, h4⟩
  | g + 1, T, x1, x2, y, z, hT, hF, hg, i1, i2, e1, e2, hb => by
    push_cast at hg
    obtain ⟨j1, s1⟩ := rowN hT i1 e1
    obtain ⟨j2, s2⟩ := rowN hT i2 e2
    have k1 : InB a b n (x1 + 1, y, z) := by simp only [InB] at *; omega
    have k2 : InB a b n (x1 + 1, y + 1, z) := by simp only [InB] at *; omega
    -- both rows continue with an `x`-domino
    have f1 : T (x1 + 1, y, z) = .E := by
      rcases (hb (x1 + 1) (by omega) (by omega)).1 with h | h
      · exact h
      · have := (rowW hT k1 h).2; rw [add_sub_cancel_right, e1] at this; simp at this
    have f2 : T (x1 + 1, y + 1, z) = .E := by
      rcases (hb (x1 + 1) (by omega) (by omega)).2 with h | h
      · exact h
      · have := (rowW hT k2 h).2; rw [add_sub_cancel_right, s1] at this; simp at this
    obtain ⟨m1, f3⟩ := rowE hT k1 f1
    have hg2 : x1 + 2 < x2 := by
      have h1 : x1 + 2 ≤ x2 := by omega
      rcases h1.lt_or_eq with h | h
      · exact h
      · have : x1 + 1 + 1 = x2 := by omega
        rw [this, e2] at f3; simp at f3
    obtain ⟨T1, V1, F1, R1, C1, n1, n2, o1⟩ := turnE hT hF k1 k2 f1 f2
    obtain ⟨T2, V2, F2, R2, C2, o2⟩ := turnN V1 F1 i1 k1 (by rw [o1 _ _ _ (by omega)]; exact e1) n1
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    have same : ∀ x' y' z', x1 + 2 < x' → T2 (x', y', z') = T (x', y', z') := by
      intro x' y' z' h
      rw [o2 _ _ _ (by omega), o1 _ _ _ (by omega)]
    have e12 : x1 + 1 + 1 = x1 + 2 := by ring
    rw [e12] at m1 n2
    obtain ⟨T3, V3, F3, R3, C3⟩ := collapse g' T2 (x1 + 2) x2 y z V2 F2 (by push_cast at hg; omega)
      m1 i2 (by rw [o2 _ _ _ (by omega)]; exact n2) (by rw [same _ _ _ hg2]; exact e2) (by
        intro x h1 h2
        rw [same _ _ _ h1, same _ _ _ h1]
        exact hb x (by omega) h2)
    exact ⟨T3, V3, F3, (R1.trans R2).trans R3, by rw [C3, C2, C1]; ring⟩

/-- If two `y`-dominoes in one row have only `x`-dominoes between them in the upper row and no
further `y`-domino of the same row, then some pair can be collapsed. -/
lemma nested (hT : Valid a b n T) (hF : Flat a b n T) : ∀ (g : ℕ) (x1 x2 y z : ℤ),
    (x2 - x1).toNat = g → x1 < x2 → InB a b n (x1, y, z) → InB a b n (x2, y, z) →
    T (x1, y, z) = .N → T (x2, y, z) = .N →
    (∀ x, x1 < x → x < x2 → T (x, y, z) ≠ .N ∧ T (x, y + 1, z) ≠ .N ∧ T (x, y + 1, z) ≠ .S) →
    ∃ T', Valid a b n T' ∧ Flat a b n T' ∧ Reach a b n T T' ∧ cntN a b n T' = cntN a b n T - 2 := by
  intro g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
    intro x1 x2 y z hg hlt i1 i2 e1 e2 hb
    obtain ⟨j1, s1⟩ := rowN hT i1 e1
    obtain ⟨j2, s2⟩ := rowN hT i2 e2
    have inb : ∀ x, x1 < x → x < x2 → InB a b n (x, y, z) ∧ InB a b n (x, y + 1, z) := by
      intro x h1 h2; simp only [InB] at *; omega
    have up : ∀ x, x1 < x → x < x2 → T (x, y + 1, z) = .E ∨ T (x, y + 1, z) = .W := by
      intro x h1 h2
      have hh := hF _ (inb x h1 h2).2
      have hh' := hb x h1 h2
      revert hh hh'; cases T (x, y + 1, z) <;> simp
    by_cases hs : ∃ x, x1 < x ∧ x < x2 ∧ T (x, y, z) = .S
    · have par := seg_even (fun x => T (x, y + 1, z)) (x2 - x1 - 1).toNat x1 x2 (by omega) (by
        intro x h1 h2
        rcases up x h1 h2 with h | h
        · obtain ⟨-, h3⟩ := rowE hT (inb x h1 h2).2 h
          refine Or.inl ⟨h, ?_, h3⟩
          by_contra h4
          have : x + 1 = x2 := by omega
          rw [this, s2] at h3; simp at h3
        · obtain ⟨-, h3⟩ := rowW hT (inb x h1 h2).2 h
          refine Or.inr ⟨h, ?_, h3⟩
          by_contra h4
          have : x - 1 = x1 := by omega
          rw [this, s1] at h3; simp at h3)
      obtain ⟨u1, u2, h1, h2, h3, h4, h5, h6⟩ := seg_pair (fun x => T (x, y, z)) x1 x2 (by omega) (by
        intro x h1 h2
        have hh := hF _ (inb x h1 h2).1
        have hh' := (hb x h1 h2).1
        have : T (x, y, z) = .E ∨ T (x, y, z) = .W ∨ T (x, y, z) = .S := by
          revert hh hh'; cases T (x, y, z) <;> simp
        rcases this with h | h | h
        · obtain ⟨-, h3⟩ := rowE hT (inb x h1 h2).1 h
          refine Or.inl ⟨h, ?_, h3⟩
          by_contra h4
          have : x + 1 = x2 := by omega
          rw [this, e2] at h3; simp at h3
        · obtain ⟨-, h3⟩ := rowW hT (inb x h1 h2).1 h
          refine Or.inr (Or.inl ⟨h, ?_, h3⟩)
          by_contra h4
          have : x - 1 = x1 := by omega
          rw [this, e1] at h3; simp at h3
        · exact Or.inr (Or.inr h)) hs
      try simp only at h4 h5 h6
      obtain ⟨m1, t1⟩ := rowS hT (inb u1 h1 (by omega)).1 h4
      obtain ⟨m2, t2⟩ := rowS hT (inb u2 (by omega) h3).1 h5
      refine ih (u2 - u1).toNat (by omega) u1 u2 (y - 1) z rfl h2 m1 m2 t1 t2 ?_
      intro x h7 h8
      have i := (inb x (by omega) (by omega)).1
      rw [sub_add_cancel]
      refine ⟨fun h => ?_, (hb x (by omega) (by omega)).1, h6 x h7 h8⟩
      have i' : InB a b n (x, y - 1, z) := by simp only [InB] at *; omega
      have := (rowN hT i' h).2
      rw [sub_add_cancel] at this
      exact h6 x h7 h8 this
    · refine collapse (x2 - x1 - 1).toNat T x1 x2 y z hT hF (by omega) i1 i2 e1 e2 ?_
      intro x h1 h2
      refine ⟨?_, up x h1 h2⟩
      have hh := hF _ (inb x h1 h2).1
      have hh' := (hb x h1 h2).1
      have hh'' : T (x, y, z) ≠ .S := fun h => hs ⟨x, h1, h2, h⟩
      revert hh hh' hh''; cases T (x, y, z) <;> simp

/-- a tiling without vertical dominoes that has a `y`-domino can lose two of them -/
lemma fewer (hae : Even a) (hT : Valid a b n T) (hF : Flat a b n T)
    (h : ∃ c, InB a b n c ∧ T c = .N) :
    ∃ T', Valid a b n T' ∧ Flat a b n T' ∧ Reach a b n T T' ∧ cntN a b n T' = cntN a b n T - 2 := by
  classical
  obtain ⟨⟨x0, y0, z⟩, i0, e0⟩ := h
  -- the last row of this floor with an `N`
  have hex : ∃ k : ℕ, ∃ x, InB a b n (x, (b : ℤ) - k, z) ∧ T (x, (b : ℤ) - k, z) = .N := by
    refine ⟨((b : ℤ) - y0).toNat, x0, ?_⟩
    have : (b : ℤ) - ((b : ℤ) - y0).toNat = y0 := by simp only [InB] at i0; omega
    rw [this]; exact ⟨i0, e0⟩
  obtain ⟨x, i1, e1⟩ := Nat.find_spec hex
  have hmin : ∀ x' y', (b : ℤ) - Nat.find hex < y' → InB a b n (x', y', z) → T (x', y', z) ≠ .N := by
    intro x' y' h1 h2 h3
    refine Nat.find_min hex (m := ((b : ℤ) - y').toNat) (by simp only [InB] at h2; omega) ⟨x', ?_⟩
    have : (b : ℤ) - ((b : ℤ) - y').toNat = y' := by simp only [InB] at h2; omega
    rw [this]; exact ⟨h2, h3⟩
  generalize (b : ℤ) - Nat.find hex = y at *
  obtain ⟨j1, s1⟩ := rowN hT i1 e1
  have inb : ∀ x : ℤ, -1 < x → x < a → InB a b n (x, y + 1, z) := by
    intro x h1 h2; simp only [InB] at *; omega
  obtain ⟨m, hm⟩ := hae
  obtain ⟨u1, u2, h1, h2, h3, h4, h5, h6⟩ := seg_pair (fun x => T (x, y + 1, z)) (-1 : ℤ) (a : ℤ) (by omega) (by
    intro x h1 h2
    have i := inb x h1 h2
    have hh := hF _ i
    have hh' := hmin x (y + 1) (by omega) i
    have : T (x, y + 1, z) = .E ∨ T (x, y + 1, z) = .W ∨ T (x, y + 1, z) = .S := by
      revert hh hh'; cases T (x, y + 1, z) <;> simp
    rcases this with h | h | h
    · obtain ⟨h3, h4⟩ := rowE hT i h
      exact Or.inl ⟨h, by simp only [InB] at h3; omega, h4⟩
    · obtain ⟨h3, h4⟩ := rowW hT i h
      exact Or.inr (Or.inl ⟨h, by simp only [InB] at h3; omega, h4⟩)
    · exact Or.inr (Or.inr h)) ⟨x, by simp only [InB] at i1; omega, by simp only [InB] at i1; omega, s1⟩
  try simp only at h4 h5 h6
  obtain ⟨m1, t1⟩ := rowS hT (inb u1 h1 (by omega)) h4
  obtain ⟨m2, t2⟩ := rowS hT (inb u2 (by omega) h3) h5
  rw [add_sub_cancel_right] at m1 m2 t1 t2
  refine nested hT hF _ u1 u2 y z rfl h2 m1 m2 t1 t2 ?_
  intro x' h7 h8
  have i := inb x' (by omega) (by omega)
  refine ⟨fun h => ?_, hmin x' (y + 1) (by omega) i, h6 x' h7 h8⟩
  have i' : InB a b n (x', y, z) := by simp only [InB] at *; omega
  exact h6 x' h7 h8 (rowN hT i' h).2

/-- the tiling by dominoes in direction `x` -/
noncomputable def canon (a b n : ℤ) : Cell → Dir := by
  classical
  exact fun c => if InB a b n c ∧ c.1 % 2 = 1 then .W else .E

lemma eq_canon (hT : Valid a b n T) (hF : Flat a b n T) (h : ∀ c, InB a b n c → T c ≠ .N) :
    T = canon a b n := by
  have key : ∀ (k : ℕ) (y z : ℤ), InB a b n (k, y, z) →
      T (k, y, z) = if (k : ℤ) % 2 = 1 then .W else .E := by
    have ew : ∀ c, InB a b n c → T c = .E ∨ T c = .W := by
      rintro ⟨x, y, z⟩ hc
      have h1 := hF _ hc
      have h2 := h _ hc
      have h3 : T (x, y, z) ≠ .S := fun h' => by
        obtain ⟨i, e⟩ := rowS hT hc h'; exact h _ i e
      revert h1 h2 h3; cases T (x, y, z) <;> simp
    intro k
    induction k with
    | zero =>
      intro y z hc
      rcases ew _ hc with h1 | h1
      · rw [h1]; simp
      · have := (rowW hT hc h1).1; simp [InB] at this
    | succ k ih =>
      intro y z hc
      have hc' : InB a b n (k, y, z) := by simp only [InB] at *; push_cast at hc; omega
      have e := ih y z hc'
      push_cast at hc ⊢
      by_cases hk : (k : ℤ) % 2 = 1
      · rw [if_pos hk] at e
        rw [if_neg (by omega)]
        rcases ew _ hc with h1 | h1
        · exact h1
        · have := (rowW hT hc h1).2
          rw [add_sub_cancel_right, e] at this; simp at this
      · rw [if_neg hk] at e
        rw [if_pos (by omega)]
        exact (rowE hT hc' e).2
  funext c
  unfold canon
  by_cases hc : InB a b n c
  · obtain ⟨x, y, z⟩ := c
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hc.1.1
    have := key k y z hc
    simp only [hc, true_and]
    convert this
  · simp only [hc, false_and, if_false]; exact hT.out c hc

/-- Flips join every tiling without vertical dominoes to `canon`. -/
theorem planar (hae : Even a) : ∀ (k : ℕ) (T : Cell → Dir), Valid a b n T → Flat a b n T →
    (cntN a b n T).toNat = k → Reach a b n T (canon a b n) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro T hT hF hk
    have nonneg : ∀ T : Cell → Dir, 0 ≤ cntN a b n T := fun T =>
      Finset.sum_nonneg fun c _ => by split <;> simp
    by_cases h : ∃ c, InB a b n c ∧ T c = .N
    · obtain ⟨T', V, F, R, C⟩ := fewer hae hT hF h
      have h1 := nonneg T'
      exact R.trans (ih _ (by omega) T' V F rfl)
    · rw [eq_canon hT hF fun c hc e => h ⟨c, hc, e⟩]; exact Reach.refl _

end
end DominoBox
