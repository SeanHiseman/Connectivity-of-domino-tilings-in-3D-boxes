import DominoBox.Exec

/-!
# Conservation and the flux identity

`vl T z κ t k s` is the flow with sign `s` through the corner `k` of the site `t`.
-/

namespace DominoBox

def vl (T : Cell → Dir) (z κ : ℤ) (t : Site) (k : Corner) (s : Bool) : ℤ :=
  val (col κ t) (T (cell t z)) (T (cell t (z + 1))) k s

instance (a b : ℤ) : DecidablePred (InR a b) := fun _ => by unfold InR; infer_instance
instance (T : Cell → Dir) (z : ℤ) : DecidablePred (Vert T z) :=
  fun _ => inferInstanceAs (Decidable (_ = _))

noncomputable def rect (a b : ℕ) : Finset Site := Finset.Ico (0 : ℤ) a ×ˢ Finset.Ico (0 : ℤ) b
noncomputable def grid (a b : ℕ) : Finset Site := Finset.Icc (0 : ℤ) a ×ˢ Finset.Icc (0 : ℤ) b

lemma mem_rect {a b : ℕ} {t : Site} : t ∈ rect a b ↔ InR a b t := by simp [rect, InR]

/-- number of dominoes that cross the side `d` of `t`; `0` outside the rectangle -/
def cr (a b : ℕ) (T : Cell → Dir) (z : ℤ) (t : Site) (d : Dir) : ℕ :=
  if InR a b t then nn (T (cell t z)) (T (cell t (z + 1))) d else 0

section
variable {a b n : ℕ} {T : Cell → Dir} {z κ : ℤ}

lemma point_symm (hT : Valid a b n T) {i : ℤ} (hi : 0 ≤ i ∧ i < n) {t : Site} {d : Dir}
    (hd : d.hor = true) (ht : InR a b t) (h : T (cell t i) = d) :
    InR a b (t + d.sh) ∧ T (cell (t + d.sh) i) = d.opp := by
  have := partner hT hi ht (by rw [h]; exact hd)
  rwa [h] at this

lemma cr_symm (hT : Valid a b n T) (hz : 0 ≤ z) (hn : z + 1 < n) (t : Site) {d : Dir}
    (hd : d.hor = true) : cr a b T z t d = cr a b T z (t + d.sh) d.opp := by
  have back : t + d.sh + d.opp.sh = t := by rw [sh_opp, add_neg_cancel_right]
  have key : ∀ i : ℤ, 0 ≤ i ∧ i < n →
      ((InR a b t ∧ T (cell t i) = d) ↔ (InR a b (t + d.sh) ∧ T (cell (t + d.sh) i) = d.opp)) := by
    intro i hi
    constructor
    · rintro ⟨h1, h2⟩; exact point_symm hT hi hd h1 h2
    · rintro ⟨h1, h2⟩
      have := point_symm hT hi (hor_opp hd) h1 h2
      rwa [back, Dir.opp_opp] at this
  have k1 := key z ⟨hz, by omega⟩
  have k2 := key (z + 1) ⟨by omega, hn⟩
  unfold cr nn
  by_cases h1 : InR a b t <;> by_cases h2 : InR a b (t + d.sh) <;>
    simp only [h1, h2, true_and, false_and, iff_false, false_iff] at k1 k2 <;>
    simp [h1, h2, k1, k2]

lemma cr_le (t : Site) {d e : Dir} (h : d ≠ e) : cr a b T z t d + cr a b T z t e ≤ 2 := by
  have : ∀ p q d e : Dir, d ≠ e → nn p q d + nn p q e ≤ 2 := by decide
  unfold cr
  split
  · exact this _ _ _ _ h
  · omega

lemma endv_pair : ∀ (b s : Bool), endv b true 0 0 s + endv (!b) false 0 0 s = 0 := by decide

/-- the flow through a corner, `0` outside the rectangle -/
def fl (a b : ℕ) (T : Cell → Dir) (z κ : ℤ) (t : Site) (k : Corner) (s : Bool) : ℤ :=
  if InR a b t then vl T z κ t k s else 0

lemma fl_eq (t : Site) (k : Corner) (s : Bool) : fl a b T z κ t k s =
    endv (col κ t) k.tau (cr a b T z t k.cw) (cr a b T z t k.ccw) s -
      (if InR a b t then 0 else endv (col κ t) k.tau 0 0 s) := by
  unfold fl cr vl val
  split <;> simp

lemma col_left (κ x y : ℤ) : col κ (x - 1, y) = !col κ (x, y) := by
  have := col_sh κ (x, y) (d := .W) rfl
  simpa [Dir.sh, Dir.vec, ← sub_eq_add_neg] using this
lemma col_down (κ x y : ℤ) : col κ (x, y - 1) = !col κ (x, y) := by
  have := col_sh κ (x, y) (d := .S) rfl
  simpa [Dir.sh, Dir.vec, ← sub_eq_add_neg] using this
lemma col_diag (κ x y : ℤ) : col κ (x - 1, y - 1) = col κ (x, y) := by
  rw [col_left, col_down, Bool.not_not]

/-- Conservation: at any vertex the flow is the one that the sites outside the rectangle miss. -/
lemma conserve (hT : Valid a b n T) (hz : 0 ≤ z) (hn : z + 1 < n) (x y : ℤ) (s : Bool) :
    fl a b T z κ (x, y) .SW s + fl a b T z κ (x - 1, y) .SE s +
      fl a b T z κ (x - 1, y - 1) .NE s + fl a b T z κ (x, y - 1) .NW s =
    -((if InR a b (x, y) then 0 else endv (col κ (x, y)) true 0 0 s) +
      (if InR a b (x - 1, y) then 0 else endv (!col κ (x, y)) false 0 0 s) +
      (if InR a b (x - 1, y - 1) then 0 else endv (col κ (x, y)) true 0 0 s) +
      (if InR a b (x, y - 1) then 0 else endv (!col κ (x, y)) false 0 0 s)) := by
  have c1 : col κ (x - 1, y) = !col κ (x, y) := by
    have := col_sh κ (x, y) (d := .W) rfl
    simpa [Dir.sh, Dir.vec, ← sub_eq_add_neg] using this
  have c2 : col κ (x, y - 1) = !col κ (x, y) := by
    have := col_sh κ (x, y) (d := .S) rfl
    simpa [Dir.sh, Dir.vec, ← sub_eq_add_neg] using this
  have c3 : col κ (x - 1, y - 1) = col κ (x, y) := by
    have := col_sh κ (x, y - 1) (d := .W) rfl
    simp only [Dir.sh, Dir.vec, Prod.mk_add_mk, add_zero, ← sub_eq_add_neg, c2, Bool.not_not] at this
    exact this
  have s1 := cr_symm hT hz hn (x, y) (d := .S) rfl
  have s2 := cr_symm hT hz hn (x, y) (d := .W) rfl
  have s3 := cr_symm hT hz hn (x - 1, y) (d := .S) rfl
  have s4 := cr_symm hT hz hn (x, y - 1) (d := .W) rfl
  simp only [Dir.sh, Dir.vec, Prod.mk_add_mk, add_zero, ← sub_eq_add_neg, Dir.opp] at s1 s2 s3 s4
  have l1 := cr_le (a := a) (b := b) (T := T) (z := z) (x, y) (d := .S) (e := .W) (by decide)
  have l2 := cr_le (a := a) (b := b) (T := T) (z := z) (x - 1, y) (d := .E) (e := .S) (by decide)
  have l3 := cr_le (a := a) (b := b) (T := T) (z := z) (x - 1, y - 1) (d := .N) (e := .E) (by decide)
  have l4 := cr_le (a := a) (b := b) (T := T) (z := z) (x, y - 1) (d := .W) (e := .N) (by decide)
  rw [← s2] at l2; rw [← s3, ← s4] at l3; rw [← s1] at l4
  simp only [fl_eq, Corner.cw, Corner.ccw, Corner.tau, c1, c2, c3]
  rw [← s1, ← s2, ← s3, ← s4]
  have := vertex4 (col κ (x, y)) s ⟨cr a b T z (x, y) .S, by omega⟩ ⟨cr a b T z (x, y) .W, by omega⟩
    ⟨cr a b T z (x - 1, y) .S, by omega⟩ ⟨cr a b T z (x, y - 1) .W, by omega⟩ l1 l2 l3 l4
  simp only at this
  linarith

/-- sum over the corners of a function on vertices, the corners listed by their vertex -/
lemma sum_corner (f : Corner → ℤ) : ∑ k, f k = f .NE + f .NW + f .SW + f .SE := by
  have : (Finset.univ : Finset Corner) = {.NE, .NW, .SW, .SE} := rfl
  rw [this]; simp [add_assoc]

/-- the total flow of a site into the weighted vertices -/
def phi (T : Cell → Dir) (z κ : ℤ) (r : Site → Bool → ℤ) (t : Site) : ℤ :=
  ∑ k, ∑ s, r (t + k.off) s * vl T z κ t k s

/-- what the four box corners contribute -/
def cornerSum (a b : ℕ) (κ : ℤ) (r : Site → Bool → ℤ) : ℤ :=
  ∑ s, (r (0, 0) s * endv (col κ (0, 0)) true 0 0 s +
    r (a, 0) s * endv (col κ (a - 1, 0)) false 0 0 s +
    r (0, b) s * endv (col κ (0, b - 1)) false 0 0 s +
    r (a, b) s * endv (col κ (a - 1, b - 1)) true 0 0 s)

lemma sum_shift (f : Site → Corner → ℤ) (k : Corner) :
    ∑ t ∈ rect a b, f (t + k.off) k =
      ∑ v ∈ grid a b, if InR a b (v - k.off) then f v k else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun t => t + k.off) (fun v => v - k.off) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    rw [mem_rect] at ht
    rw [Finset.mem_filter, add_sub_cancel_right]
    refine ⟨?_, ht⟩
    obtain ⟨x, y⟩ := t
    simp only [InR] at ht
    cases k <;> simp [grid, Corner.off] <;> omega
  · intro v hv; exact mem_rect.2 (Finset.mem_filter.1 hv).2
  · intro t _; simp
  · intro v _; simp
  · intro t _; rfl

/-- The flux identity. -/
theorem flux (ha : 0 < a) (hb : 0 < b) (hT : Valid a b n T) (hz : 0 ≤ z) (hn : z + 1 < n)
    (r : Site → Bool → ℤ) : ∑ t ∈ rect a b, phi T z κ r t = cornerSum a b κ r := by
  have h1 : ∑ t ∈ rect a b, phi T z κ r t =
      ∑ v ∈ grid a b, ∑ k, ∑ s, r v s * fl a b T z κ (v - k.off) k s := by
    unfold phi
    rw [Finset.sum_comm, Finset.sum_comm (s := grid a b)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := sum_shift (a := a) (b := b) (fun v k => ∑ s, r v s * vl T z κ (v - k.off) k s) k
    simp only [add_sub_cancel_right] at this
    rw [this]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold fl
    split <;> simp
  rw [h1]
  set g : Site → ℤ := fun v => ∑ k, ∑ s, r v s * fl a b T z κ (v - k.off) k s with hg
  have h2 : ∀ x y : ℤ, g (x, y) = ∑ s, r (x, y) s *
      -((if InR a b (x, y) then 0 else endv (col κ (x, y)) true 0 0 s) +
      (if InR a b (x - 1, y) then 0 else endv (!col κ (x, y)) false 0 0 s) +
      (if InR a b (x - 1, y - 1) then 0 else endv (col κ (x, y)) true 0 0 s) +
      (if InR a b (x, y - 1) then 0 else endv (!col κ (x, y)) false 0 0 s)) := by
    intro x y
    rw [hg]
    simp only
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← conserve hT hz hn, sum_corner]
    simp only [Corner.off, Prod.mk_sub_mk, sub_zero]
    ring
  have h3 : ∀ v ∈ grid a b, v ∉ ({(0, 0), ((a : ℤ), 0), (0, (b : ℤ)), ((a : ℤ), (b : ℤ))} : Finset Site) →
      g v = 0 := by
    rintro ⟨x, y⟩ hv hnv
    simp only [grid, Finset.mem_product, Finset.mem_Icc] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or] at hnv
    rw [h2]
    refine Finset.sum_eq_zero fun s _ => ?_
    have e := endv_pair (col κ (x, y)) s
    simp only [InR]
    by_cases A : 0 ≤ x ∧ x < a <;> by_cases A' : 0 ≤ x - 1 ∧ x - 1 < a <;>
      by_cases B : 0 ≤ y ∧ y < b <;> by_cases B' : 0 ≤ y - 1 ∧ y - 1 < b <;>
      simp only [A, A', B, B', and_self, and_true, and_false, if_true, if_false, add_zero, zero_add,
        neg_zero, mul_zero] <;>
      first
      | (rw [e]; simp; done)
      | (rw [add_comm, e]; simp; done)
      | (exfalso; omega)
  have sub : ({(0, 0), ((a : ℤ), 0), (0, (b : ℤ)), ((a : ℤ), (b : ℤ))} : Finset Site) ⊆ grid a b := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> simp [grid]
  rw [← Finset.sum_subset sub h3]
  have ha' : (a : ℤ) ≠ 0 := by omega
  have hb' : (b : ℤ) ≠ 0 := by omega
  rw [Finset.sum_insert (by simp [ha'.symm, hb'.symm]), Finset.sum_insert (by simp [ha', hb'.symm]),
    Finset.sum_insert (by simp [ha'.symm]), Finset.sum_singleton, h2, h2, h2, h2]
  unfold cornerSum
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, add_assoc, add_assoc]
  have t5 : 1 ≤ a := ha
  have t6 : 1 ≤ b := hb
  congr 1
  · refine Finset.sum_congr rfl fun s _ => ?_
    have e := endv_pair (col κ (0, 0)) s
    simp [InR, ha, hb, t5, t6]
    left; linarith
  congr 1
  · refine Finset.sum_congr rfl fun s _ => ?_
    have e := endv_pair (col κ ((a : ℤ), 0)) s
    rw [col_left]
    simp [InR, ha, hb, t5, t6]
    left; linarith
  congr 1
  · refine Finset.sum_congr rfl fun s _ => ?_
    have e := endv_pair (col κ (0, (b : ℤ))) s
    rw [col_down]
    simp [InR, ha, hb, t5, t6]
    left; linarith
  · refine Finset.sum_congr rfl fun s _ => ?_
    have e := endv_pair (col κ ((a : ℤ), (b : ℤ))) s
    rw [col_diag]
    simp [InR, ha, hb, t5, t6]
    left; linarith

end
end DominoBox
