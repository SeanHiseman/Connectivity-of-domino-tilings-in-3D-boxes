import DominoBox.Transport

/-!
# A move turns a tiling into a tiling

This is not needed for the theorem. It shows that all sets on the way from one tiling to another
are tilings of the same region.
-/

namespace DominoBox

lemma replace {R : Finset Cell} {𝒯 old new : Finset (Finset Cell)} (h : IsTiling R 𝒯)
    (ho : old ⊆ 𝒯) (hd : ∀ D ∈ new, ∃ c, ∃ u ∈ units, D = {c, c + u})
    (hc : ∀ x, (∃ D ∈ new, x ∈ D) ↔ ∃ D ∈ old, x ∈ D)
    (hn : ∀ x, ∀ D ∈ new, ∀ D' ∈ new, x ∈ D → x ∈ D' → D = D') :
    IsTiling R ((𝒯 \ old) ∪ new) := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · intro D hD
    rcases Finset.mem_union.1 hD with hD | hD
    · exact h1 D (Finset.mem_sdiff.1 hD).1
    · refine ⟨fun x hx => ?_, hd D hD⟩
      obtain ⟨D', h3, h4⟩ := (hc x).1 ⟨D, hD, hx⟩
      exact (h1 D' (ho h3)).1 h4
  · intro x hx
    obtain ⟨D, ⟨hD, hxD⟩, hu⟩ := h2 x hx
    by_cases hold : D ∈ old
    · obtain ⟨D', h3, h4⟩ := (hc x).2 ⟨D, hold, hxD⟩
      refine ⟨D', ⟨Finset.mem_union_right _ h3, h4⟩, ?_⟩
      rintro E ⟨hE, hxE⟩
      rcases Finset.mem_union.1 hE with hE | hE
      · obtain ⟨h5, h6⟩ := Finset.mem_sdiff.1 hE
        exact absurd (hu E ⟨h5, hxE⟩ ▸ hold) h6
      · exact hn x E hE D' h3 hxE h4
    · refine ⟨D, ⟨Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hD, hold⟩), hxD⟩, ?_⟩
      rintro E ⟨hE, hxE⟩
      rcases Finset.mem_union.1 hE with hE | hE
      · exact hu E ⟨(Finset.mem_sdiff.1 hE).1, hxE⟩
      · obtain ⟨D', h3, h4⟩ := (hc x).1 ⟨E, hE, hxE⟩
        exact absurd (hu D' ⟨ho h3, h4⟩ ▸ h3) hold

lemma ring_or (p1 p2 p3 q1 q2 q3 : Prop) : ((p2 ∨ q1) ∨ (p3 ∨ q2) ∨ p1 ∨ q3) ↔
    ((p1 ∨ q1) ∨ (p2 ∨ q2) ∨ p3 ∨ q3) := by
  constructor <;> rintro ((h | h) | (h | h) | h | h) <;> simp [h]

lemma dir_perp {d e : Dir} (h : Perp d.vec e.vec) : d.perp e = true := by
  revert h; cases d <;> cases e <;> simp [Perp, Dir.vec, Dir.perp, Dir.opp]

theorem Move.isTiling {R : Finset Cell} {𝒯 𝒯' : Finset (Finset Cell)} (h : IsTiling R 𝒯)
    (hm : Move 𝒯 𝒯') : IsTiling R 𝒯' := by
  rcases hm with ⟨c, u, hu, v, hv, p, m1, m2, rfl⟩ |
    ⟨c, u, hu, v, hv, w, hw, p1, p2, p3, m1, m2, m3, rfl⟩
  · obtain ⟨d, rfl⟩ := exists_dir hu
    obtain ⟨e, rfl⟩ := exists_dir hv
    have a1 : d.vec ≠ 0 := vec_ne_zero d
    have a2 : d.vec ≠ e.vec := p.1
    have a3 : d.vec + e.vec ≠ 0 := fun h => p.2 (eq_neg_of_add_eq_zero_left h)
    refine replace h ?_ ?_ ?_ ?_
    · intro D hD
      simp only [Finset.mem_insert, Finset.mem_singleton] at hD
      rcases hD with rfl | rfl <;> assumption
    · intro D hD
      simp only [Finset.mem_insert, Finset.mem_singleton] at hD
      rcases hD with rfl | rfl
      exacts [⟨_, _, hv, rfl⟩, ⟨_, _, hv, rfl⟩]
    · intro x
      simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
      rw [add_right_comm c e.vec d.vec]
      exact or_or_or_comm
    · intro x D hD D' hD' hx hx'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hD hD'
      have dis : x ∈ ({c, c + e.vec} : Finset Cell) → x ∈ ({c + d.vec, c + d.vec + e.vec} : Finset Cell) →
          False := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (rfl | rfl) (h | h)
        · exact a1 (left_eq_add.1 h)
        · rw [add_assoc] at h; exact a3 (left_eq_add.1 h)
        · exact a2 (add_left_cancel h).symm
        · rw [add_right_comm] at h; exact a1 (left_eq_add.1 h)
      rcases hD with rfl | rfl <;> rcases hD' with rfl | rfl
      · rfl
      · exact (dis hx hx').elim
      · exact (dis hx' hx).elim
      · rfl
  · obtain ⟨d, rfl⟩ := exists_dir hu
    obtain ⟨e, rfl⟩ := exists_dir hv
    obtain ⟨f, rfl⟩ := exists_dir hw
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15⟩ :=
      trit_ne d e f (dir_perp p1) (dir_perp p2) (dir_perp p3)
    refine replace h ?_ ?_ ?_ ?_
    · intro D hD
      simp only [Finset.mem_insert, Finset.mem_singleton] at hD
      rcases hD with rfl | rfl | rfl <;> assumption
    · intro D hD
      simp only [Finset.mem_insert, Finset.mem_singleton] at hD
      rcases hD with rfl | rfl | rfl
      exacts [⟨_, _, hu, rfl⟩, ⟨_, _, hv, rfl⟩, ⟨_, _, hw, rfl⟩]
    · intro x
      simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
      rw [add_right_comm c e.vec d.vec, add_right_comm c f.vec e.vec, add_right_comm c d.vec f.vec]
      exact ring_or _ _ _ _ _ _
    · intro x D hD D' hD' hx hx'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hD hD'
      have g1 := add_comm e.vec d.vec
      have g2 := add_comm f.vec e.vec
      have g3 := add_comm d.vec f.vec
      have dis : ∀ y : Cell, ((y = e.vec ∨ y = e.vec + d.vec) → (y = f.vec ∨ y = f.vec + e.vec) → False) ∧
          ((y = e.vec ∨ y = e.vec + d.vec) → (y = d.vec ∨ y = d.vec + f.vec) → False) ∧
          ((y = f.vec ∨ y = f.vec + e.vec) → (y = d.vec ∨ y = d.vec + f.vec) → False) := by
        intro y
        rw [g1, g2, g3]
        refine ⟨?_, ?_, ?_⟩
        · rintro (rfl | rfl) (h | h)
          exacts [n3 h.symm, n8 h.symm, n6 h, n10 h.symm]
        · rintro (rfl | rfl) (h | h)
          exacts [n1 h, n12 h.symm, n4 h, n14 h.symm]
        · rintro (rfl | rfl) (h | h)
          exacts [n2 h, n13 h.symm, n7 h, n15 h.symm]
      obtain ⟨d1, d2, d3⟩ := dis (x - c)
      have mem : ∀ s t : Cell, x ∈ ({c + s, c + s + t} : Finset Cell) → (x - c = s ∨ x - c = s + t) := by
        intro s t hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · left; abel
        · right; abel
      rcases hD with rfl | rfl | rfl <;> rcases hD' with rfl | rfl | rfl
      · rfl
      · exact (d1 (mem _ _ hx) (mem _ _ hx')).elim
      · exact (d2 (mem _ _ hx) (mem _ _ hx')).elim
      · exact (d1 (mem _ _ hx') (mem _ _ hx)).elim
      · rfl
      · exact (d3 (mem _ _ hx) (mem _ _ hx')).elim
      · exact (d2 (mem _ _ hx') (mem _ _ hx)).elim
      · exact (d3 (mem _ _ hx') (mem _ _ hx)).elim
      · rfl

end DominoBox
