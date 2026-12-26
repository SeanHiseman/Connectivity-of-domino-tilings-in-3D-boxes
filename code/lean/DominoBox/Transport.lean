import DominoBox.Planar

/-!
# From sets of dominoes to functions, and permutations of the coordinates
-/

namespace DominoBox

lemma vec_inj {d e : Dir} (h : d.vec = e.vec) : d = e := by
  revert h; cases d <;> cases e <;> simp [Dir.vec]

lemma exists_dir {u : Cell} (h : u ∈ units) : ∃ d : Dir, u = d.vec := by
  simp only [units, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨.E, rfl⟩, ⟨.W, rfl⟩, ⟨.N, rfl⟩, ⟨.S, rfl⟩, ⟨.U, rfl⟩, ⟨.D, rfl⟩]

lemma vec_ne_zero (d : Dir) : d.vec ≠ 0 := by cases d <;> decide

/-- Every tiling of the box comes from a function. -/
theorem exists_fn {a b n : ℕ} {𝒯 : Finset (Finset Cell)} (h : IsTiling (box a b n) 𝒯) :
    ∃ T, Valid a b n T ∧ Phi a b n T = 𝒯 := by
  classical
  obtain ⟨h1, h2⟩ := h
  have ex : ∀ c, c ∈ box a b n → ∃ d : Dir, ({c, c + d.vec} : Finset Cell) ∈ 𝒯 := by
    intro c hc
    obtain ⟨D, ⟨hD, hcD⟩, -⟩ := h2 c hc
    obtain ⟨-, c0, u, hu, rfl⟩ := h1 D hD
    obtain ⟨d, rfl⟩ := exists_dir hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcD
    rcases hcD with rfl | rfl
    · exact ⟨d, hD⟩
    · refine ⟨d.opp, ?_⟩
      rw [Dir.vec_opp, add_neg_cancel_right, Finset.pair_comm]; exact hD
  let T : Cell → Dir := fun c => if hc : c ∈ box a b n then (ex c hc).choose else .E
  have hT : ∀ c, c ∈ box a b n → ({c, c + (T c).vec} : Finset Cell) ∈ 𝒯 := by
    intro c hc
    simp only [T, dif_pos hc]
    exact (ex c hc).choose_spec
  have hin : ∀ c, c ∈ box a b n → c + (T c).vec ∈ box a b n := fun c hc =>
    (h1 _ (hT c hc)).1 (by simp)
  refine ⟨T, ⟨fun c hc => mem_box.1 (hin c (mem_box.2 hc)), fun c hc => ?_, fun c hc => ?_⟩, ?_⟩
  · have hc := mem_box.2 hc
    have h3 := hT c hc
    have h4 := hT _ (hin c hc)
    have e := (h2 _ (hin c hc)).unique ⟨h4, by simp⟩ ⟨h3, by simp⟩
    have h5 : c + (T c).vec + (T (c + (T c).vec)).vec ∈ ({c, c + (T c).vec} : Finset Cell) := by
      rw [← e]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h5
    rcases h5 with h5 | h5
    · apply vec_inj
      rw [Dir.vec_opp]
      rw [add_assoc] at h5
      have := add_eq_left.1 h5
      exact (neg_eq_of_add_eq_zero_right this).symm
    · exact absurd (add_eq_left.1 h5) (vec_ne_zero _)
  · simp only [T, dif_neg (fun h => hc (mem_box.1 h))]
  · ext D
    simp only [Phi, Finset.mem_image, dom]
    constructor
    · rintro ⟨c, hc, rfl⟩; exact hT c hc
    · intro hD
      obtain ⟨hs, c, u, hu, rfl⟩ := h1 D hD
      have hc := hs (Finset.mem_insert_self _ _)
      exact ⟨c, hc, (h2 c hc).unique ⟨hT c hc, by simp⟩ ⟨hD, by simp⟩⟩

section
variable (σ : Cell → Cell) (hadd : ∀ x y, σ (x + y) = σ x + σ y) (hinv : ∀ x, σ (σ x) = x)
  (hu : ∀ u ∈ units, σ u ∈ units)

/-- the image of a set of dominoes under a map of the cells -/
def Im (σ : Cell → Cell) (𝒯 : Finset (Finset Cell)) : Finset (Finset Cell) :=
  𝒯.image (Finset.image σ)

include hinv in
lemma inj_of : Function.Injective σ := fun x y h => by rw [← hinv x, h, hinv]

include hinv in
lemma im_im (𝒯 : Finset (Finset Cell)) : Im σ (Im σ 𝒯) = 𝒯 := by
  have h2 : σ ∘ σ = id := funext hinv
  have : (Finset.image σ) ∘ (Finset.image σ) = id := by
    funext D; simp [Finset.image_image, h2]
  unfold Im; rw [Finset.image_image, this, Finset.image_id]

include hadd hinv in
lemma perp_map {u v : Cell} (h : Perp u v) : Perp (σ u) (σ v) := by
  have hi := inj_of σ hinv
  have h0 : σ 0 = 0 := by have := hadd 0 0; simpa using this
  have hn : σ (-v) = - σ v := by
    have := hadd v (-v); rw [add_neg_cancel, h0] at this
    exact (neg_eq_of_add_eq_zero_right this.symm).symm
  exact ⟨fun e => h.1 (hi e), fun e => h.2 (hi (by rw [hn]; exact e))⟩

include hadd in
lemma im_pair (c u : Cell) : Finset.image σ {c, c + u} = {σ c, σ c + σ u} := by
  rw [Finset.image_insert, Finset.image_singleton, hadd]

include hadd hinv hu in
lemma move_map {𝒯 𝒯' : Finset (Finset Cell)} (h : Move 𝒯 𝒯') : Move (Im σ 𝒯) (Im σ 𝒯') := by
  have hI : Function.Injective (Finset.image σ) := Finset.image_injective (inj_of σ hinv)
  have mem : ∀ {c u : Cell}, {c, c + u} ∈ 𝒯 → {σ c, σ c + σ u} ∈ Im σ 𝒯 := by
    intro c u h
    rw [← im_pair σ hadd]; exact Finset.mem_image_of_mem _ h
  rcases h with ⟨c, u, hu1, v, hv, p, m1, m2, rfl⟩ | ⟨c, u, hu1, v, hv, w, hw, p1, p2, p3, m1, m2, m3, rfl⟩
  · refine Or.inl ⟨σ c, σ u, hu u hu1, σ v, hu v hv, perp_map σ hadd hinv p, mem m1, ?_, ?_⟩
    · have := mem m2; rwa [hadd] at this
    · unfold Im
      rw [Finset.image_union, Finset.image_sdiff _ _ hI]
      simp only [Finset.image_insert, Finset.image_singleton, hadd]
  · refine Or.inr ⟨σ c, σ u, hu u hu1, σ v, hu v hv, σ w, hu w hw, perp_map σ hadd hinv p1,
      perp_map σ hadd hinv p2, perp_map σ hadd hinv p3, ?_, ?_, ?_, ?_⟩
    · have := mem m1; rwa [hadd] at this
    · have := mem m2; rwa [hadd] at this
    · have := mem m3; rwa [hadd] at this
    · unfold Im
      rw [Finset.image_union, Finset.image_sdiff _ _ hI]
      simp only [Finset.image_insert, Finset.image_singleton, hadd]

include hadd hinv hu in
lemma joined_map {𝒯 𝒯' : Finset (Finset Cell)} (h : Joined (Im σ 𝒯) (Im σ 𝒯')) : Joined 𝒯 𝒯' := by
  have : Joined (Im σ (Im σ 𝒯)) (Im σ (Im σ 𝒯')) :=
    Relation.ReflTransGen.lift (Im σ) (fun _ _ h => move_map σ hadd hinv hu h) _ _ h
  rwa [im_im σ hinv, im_im σ hinv] at this

include hadd hinv hu in
lemma tiling_map {R R' : Finset Cell} (hR : ∀ c, c ∈ R' ↔ σ c ∈ R) {𝒯 : Finset (Finset Cell)}
    (h : IsTiling R 𝒯) : IsTiling R' (Im σ 𝒯) := by
  obtain ⟨h1, h2⟩ := h
  have hi := inj_of σ hinv
  constructor
  · intro D hD
    obtain ⟨D0, hD0, rfl⟩ := Finset.mem_image.1 hD
    obtain ⟨hs, c, u, hu1, rfl⟩ := h1 D0 hD0
    refine ⟨?_, σ c, σ u, hu u hu1, im_pair σ hadd c u⟩
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    rw [hR, hinv]; exact hs hy
  · intro c hc
    obtain ⟨D, ⟨hD, hcD⟩, hun⟩ := h2 (σ c) ((hR c).1 hc)
    refine ⟨Finset.image σ D, ⟨Finset.mem_image_of_mem _ hD,
      Finset.mem_image.2 ⟨σ c, hcD, hinv c⟩⟩, ?_⟩
    rintro D' ⟨hD', hcD'⟩
    obtain ⟨D0, hD0, rfl⟩ := Finset.mem_image.1 hD'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hcD'
    rw [hinv] at hun
    rw [hun D0 ⟨hD0, hy⟩]
end

end DominoBox
