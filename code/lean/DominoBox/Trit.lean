import DominoBox.Fn

/-! # The trit on functions -/

namespace DominoBox

/-- membership in an explicit list of cells or dominoes, up to syntactic equality -/
macro "pick" : tactic =>
  `(tactic| repeat (first | with_reducible exact True.intro | with_reducible rfl | (refine Or.inl ?_; first | with_reducible exact True.intro | with_reducible rfl) | refine Or.inr ?_))

section moves
variable {a b n : ℕ} {T : Cell → Dir}

def tritFn (T : Cell → Dir) (c : Cell) (d e f : Dir) : Cell → Dir := fun x =>
  if x = c + d.vec then f else if x = c + e.vec then d else if x = c + f.vec then e
  else if x = c + d.vec + e.vec then d.opp else if x = c + e.vec + f.vec then e.opp
  else if x = c + f.vec + d.vec then f.opp else T x

lemma trit_nodup : ∀ d e f : Dir, d.perp e = true → e.perp f = true → f.perp d = true →
    [f.vec + d.vec, e.vec + f.vec, d.vec + e.vec, f.vec, e.vec, d.vec].Nodup := by decide

lemma trit_ne (d e f : Dir) (h1 : d.perp e = true) (h2 : e.perp f = true)
    (h3 : f.perp d = true) :
    e.vec ≠ d.vec ∧ f.vec ≠ d.vec ∧ f.vec ≠ e.vec ∧
    d.vec + e.vec ≠ d.vec ∧ d.vec + e.vec ≠ e.vec ∧ d.vec + e.vec ≠ f.vec ∧
    e.vec + f.vec ≠ d.vec ∧ e.vec + f.vec ≠ e.vec ∧ e.vec + f.vec ≠ f.vec ∧
    e.vec + f.vec ≠ d.vec + e.vec ∧
    f.vec + d.vec ≠ d.vec ∧ f.vec + d.vec ≠ e.vec ∧ f.vec + d.vec ≠ f.vec ∧
    f.vec + d.vec ≠ d.vec + e.vec ∧ f.vec + d.vec ≠ e.vec + f.vec := by
  have h := trit_nodup d e f h1 h2 h3
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
    and_true, List.nodup_nil] at h
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, ⟨b1, b2, b3, b4⟩, ⟨c1, c2, c3⟩, ⟨d1, d2⟩, e1⟩ := h
  exact ⟨e1, d2, d1, c3, c2, c1, b4, b3, b2, b1, a5, a4, a3, a2, a1⟩

lemma trit_move1 (hT : Valid a b n T) {c : Cell} {d e f : Dir} (hde : d.perp e = true)
    (hef : e.perp f = true) (hfd : f.perp d = true)
    (hd : InB a b n (c + d.vec)) (he : InB a b n (c + e.vec)) (hf : InB a b n (c + f.vec))
    (h1 : T (c + d.vec) = e) (h2 : T (c + e.vec) = f) (h3 : T (c + f.vec) = d) :
    Valid a b n (tritFn T c d e f) ∧
      Joined (Phi a b n T) (Phi a b n (tritFn T c d e f)) := by
  have g1 := hT.symm _ hd
  have g2 := hT.symm _ he
  have g3 := hT.symm _ hf
  have i1 := hT.inb _ hd
  have i2 := hT.inb _ he
  have i3 := hT.inb _ hf
  rw [h1] at g1 i1; rw [h2] at g2 i2; rw [h3] at g3 i3
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15⟩ :=
    trit_ne d e f hde hef hfd
  have f1 : tritFn T c d e f (c + d.vec) = f := by simp [tritFn]
  have f2 : tritFn T c d e f (c + e.vec) = d := by simp [tritFn, n1]
  have f3 : tritFn T c d e f (c + f.vec) = e := by simp [tritFn, n2, n3]
  have f4 : tritFn T c d e f (c + d.vec + e.vec) = d.opp := by
    simp only [tritFn, add_assoc, add_right_inj, n4, n5, n6, if_true, if_false]
  have f5 : tritFn T c d e f (c + e.vec + f.vec) = e.opp := by
    simp only [tritFn, add_assoc, add_right_inj, n7, n8, n9, n10, if_true, if_false]
  have f6 : tritFn T c d e f (c + f.vec + d.vec) = f.opp := by
    simp only [tritFn, add_assoc, add_right_inj, n11, n12, n13, n14, n15, if_true, if_false]
  have hoff : ∀ x, x ∉ ({c + d.vec, c + e.vec, c + f.vec, c + d.vec + e.vec, c + e.vec + f.vec,
      c + f.vec + d.vec} : Finset Cell) → tritFn T c d e f x = T x := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    simp [tritFn, hx]
  have hQ : ∀ x ∈ ({c + d.vec, c + e.vec, c + f.vec, c + d.vec + e.vec, c + e.vec + f.vec,
      c + f.vec + d.vec} : Finset Cell), InB a b n x := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro x (rfl | rfl | rfl | rfl | rfl | rfl) <;> assumption
  have c1 : c + e.vec + d.vec = c + d.vec + e.vec := add_right_comm _ _ _
  have c2 : c + f.vec + e.vec = c + e.vec + f.vec := add_right_comm _ _ _
  have c3 : c + d.vec + f.vec = c + f.vec + d.vec := add_right_comm _ _ _
  have k (x y : Cell) : x + y + -y = x := by abel
  have k1 : c + d.vec + e.vec + -d.vec = c + e.vec := by abel
  have k2 : c + e.vec + f.vec + -e.vec = c + f.vec := by abel
  have k3 : c + f.vec + d.vec + -f.vec = c + d.vec := by abel
  refine ⟨valid_of_local hT _ hQ hoff ?_ ?_, Relation.ReflTransGen.single (Or.inr ?_)⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro x (rfl | rfl | rfl | rfl | rfl | rfl)
    · simp only [h1]; pick
    · simp only [h2]; pick
    · simp only [h3]; pick
    · simp only [g1, Dir.vec_opp, k]; pick
    · simp only [g2, Dir.vec_opp, k]; pick
    · simp only [g3, Dir.vec_opp, k]; pick
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro x (rfl | rfl | rfl | rfl | rfl | rfl)
    · simp only [f1, c3, f6]; exact ⟨by pick, by pick⟩
    · simp only [f2, c1, f4]; exact ⟨by pick, by pick⟩
    · simp only [f3, c2, f5]; exact ⟨by pick, by pick⟩
    · simp only [f4, Dir.vec_opp, k1, f2, Dir.opp_opp]; exact ⟨by pick, by pick⟩
    · simp only [f5, Dir.vec_opp, k2, f3, Dir.opp_opp]; exact ⟨by pick, by pick⟩
    · simp only [f6, Dir.vec_opp, k3, f1, Dir.opp_opp]; exact ⟨by pick, by pick⟩
  · refine ⟨c, d.vec, d.vec_mem, e.vec, e.vec_mem, f.vec, f.vec_mem, Dir.vec_perp hde,
      Dir.vec_perp hef, Dir.vec_perp hfd, ?_, ?_, ?_, ?_⟩
    · exact Finset.mem_image.2 ⟨_, mem_box.2 hd, by simp only [dom, h1]⟩
    · exact Finset.mem_image.2 ⟨_, mem_box.2 he, by simp only [dom, h2]⟩
    · exact Finset.mem_image.2 ⟨_, mem_box.2 hf, by simp only [dom, h3]⟩
    · refine phi_local _ _ _ hQ hoff ?_ ?_ ?_ ?_
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro x (rfl | rfl | rfl | rfl | rfl | rfl)
        · simp only [dom, h1]; pick
        · simp only [dom, h2]; pick
        · simp only [dom, h3]; pick
        · simp only [dom, g1, Dir.vec_opp, k]; rw [Finset.pair_comm]; pick
        · simp only [dom, g2, Dir.vec_opp, k]; rw [Finset.pair_comm]; pick
        · simp only [dom, g3, Dir.vec_opp, k]; rw [Finset.pair_comm]; pick
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro D (rfl | rfl | rfl) x hx <;>
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢ <;>
          rcases hx with rfl | rfl <;> pick
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro x (rfl | rfl | rfl | rfl | rfl | rfl)
        · simp only [dom, f1]; pick
        · simp only [dom, f2]; pick
        · simp only [dom, f3]; pick
        · simp only [dom, f4, Dir.vec_opp, k1]; rw [Finset.pair_comm, ← c1]; pick
        · simp only [dom, f5, Dir.vec_opp, k2]; rw [Finset.pair_comm, ← c2]; pick
        · simp only [dom, f6, Dir.vec_opp, k3]; rw [Finset.pair_comm, ← c3]; pick
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro D (rfl | rfl | rfl)
        · exact ⟨c + e.vec, by pick, by simp only [dom, f2]⟩
        · exact ⟨c + f.vec, by pick, by simp only [dom, f3]⟩
        · exact ⟨c + d.vec, by pick, by simp only [dom, f1]⟩

end moves
end DominoBox
