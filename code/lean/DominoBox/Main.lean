import DominoBox.Count
import DominoBox.Transport

/-!
# The theorem
-/

namespace DominoBox

/-- the case that the first side is even -/
theorem connected_of_even {a b n : ℕ} (hae : Even a) {𝒯 𝒯' : Finset (Finset Cell)}
    (h : IsTiling (box a b n) 𝒯) (h' : IsTiling (box a b n) 𝒯') : Joined 𝒯 𝒯' := by
  obtain ⟨T, hT, rfl⟩ := exists_fn h
  obtain ⟨T', hT', rfl⟩ := exists_fn h'
  by_cases h0 : 0 < a ∧ 0 < b
  · obtain ⟨S, v1, r1, f1⟩ := flatten h0.1 h0.2 hae hT
    obtain ⟨S', v2, r2, f2⟩ := flatten h0.1 h0.2 hae hT'
    have r3 := r1.trans (planar hae _ S v1 f1 rfl)
    have r4 := r2.trans (planar hae _ S' v2 f2 rfl)
    exact r3.1.trans r4.2
  · have : box a b n = ∅ := by
      ext c
      rw [mem_box]
      simp only [InB, Finset.notMem_empty, iff_false]
      omega
    unfold Phi; rw [this]; exact Relation.ReflTransGen.refl

/-- exchange of the first two coordinates -/
def swapXY (c : Cell) : Cell := (c.2.1, c.1, c.2.2)
/-- exchange of the first and the last coordinate -/
def swapXZ (c : Cell) : Cell := (c.2.2, c.2.1, c.1)

/-- **Main theorem.** Any two domino tilings of a box of even volume are joined by flips and
trits. -/
theorem box_connected (a b n : ℕ) (hV : Even (a * b * n)) (𝒯 𝒯' : Finset (Finset Cell))
    (h : IsTiling (box a b n) 𝒯) (h' : IsTiling (box a b n) 𝒯') : Joined 𝒯 𝒯' := by
  rcases Nat.even_mul.1 hV with hV | hn
  · rcases Nat.even_mul.1 hV with ha | hb
    · exact connected_of_even ha h h'
    · have hu : ∀ u ∈ units, swapXY u ∈ units := by decide
      have hR : ∀ c, c ∈ box b a n ↔ swapXY c ∈ box a b n := by
        intro c; rw [mem_box, mem_box]; simp only [InB, swapXY]; tauto
      exact joined_map swapXY (fun _ _ => rfl) (fun _ => rfl) hu (connected_of_even hb
        (tiling_map swapXY (fun _ _ => rfl) (fun _ => rfl) hu hR h)
        (tiling_map swapXY (fun _ _ => rfl) (fun _ => rfl) hu hR h'))
  · have hu : ∀ u ∈ units, swapXZ u ∈ units := by decide
    have hR : ∀ c, c ∈ box n b a ↔ swapXZ c ∈ box a b n := by
      intro c; rw [mem_box, mem_box]; simp only [InB, swapXZ]; tauto
    exact joined_map swapXZ (fun _ _ => rfl) (fun _ => rfl) hu (connected_of_even hn
      (tiling_map swapXZ (fun _ _ => rfl) (fun _ => rfl) hu hR h)
      (tiling_map swapXZ (fun _ _ => rfl) (fun _ => rfl) hu hR h'))

end DominoBox

#print axioms DominoBox.box_connected
