import DominoBox.Paths

/-!
# Lemma 5 and Proposition 6: the count in one slab
-/

namespace DominoBox

/-- the site has a hole of the slab: a domino that leaves the slab -/
def Hole (T : Cell → Dir) (z : ℤ) (t : Site) : Prop :=
  T (cell t z) = .D ∨ T (cell t (z + 1)) = .U

/-- number of hole cells of a site -/
def hol (T : Cell → Dir) (z : ℤ) (t : Site) : ℤ :=
  (if T (cell t z) = .D then 1 else 0) + (if T (cell t (z + 1)) = .U then 1 else 0)

def ver (T : Cell → Dir) (z : ℤ) (t : Site) : ℤ := if Vert T z t then 1 else 0

/-- number of verticals of the slab -/
noncomputable def cnt (a b : ℕ) (T : Cell → Dir) (z : ℤ) : ℤ := ∑ t ∈ rect a b, ver T z t

/-- the excess: twice the number of verticals minus the number of hole cells -/
noncomputable def exc (a b : ℕ) (T : Cell → Dir) (z : ℤ) : ℤ :=
  ∑ t ∈ rect a b, (2 * ver T z t - hol T z t)

lemma val_vert : ∀ (k : Corner) (s : Bool), val true .U .D k s = 0 ∨ val true .U .D k s = 1 := by
  decide

section
variable {a b n : ℕ} {T : Cell → Dir} {z κ : ℤ}

/-- number of cells without horizontal domino -/
lemma nonhor (hT : Valid a b n T) (hz : 0 ≤ z) (hn : z + 1 < n) {t : Site} (ht : InR a b t) :
    ((if (T (cell t z)).hor then 0 else 1) + (if (T (cell t (z + 1))).hor then 0 else 1) : ℤ) =
      2 * ver T z t + hol T z t := by
  have h := vert_up hT hz hn ht
  have key : ∀ p q : Dir, (p = .U ↔ q = .D) →
      ((if p.hor then 0 else 1) + (if q.hor then 0 else 1) : ℤ) =
      2 * (if p = .U then 1 else 0) + ((if p = .D then 1 else 0) + (if q = .U then 1 else 0)) := by
    decide
  simp only [ver, hol, Vert]
  convert key _ _ h
  rfl

/-- (1): the excess counted by colours -/
lemma balance (ha : 0 < a) (hb : 0 < b) (hae : Even a) (hT : Valid a b n T) (hz : 0 ≤ z)
    (hn : z + 1 < n) :
    ∑ t ∈ rect a b, (if col κ t then 1 else -1) * (2 * ver T z t + hol T z t) = 0 := by
  have h := flux (κ := κ) ha hb hT hz hn (fun _ _ => 1)
  have h2 : cornerSum a b κ (fun _ _ => 1) = 0 := by
    obtain ⟨m, hm⟩ := hae
    have c1 : col κ ((a : ℤ) - 1, 0) = !col κ (0, 0) := by
      simp only [col, ← decide_not, decide_eq_decide]; omega
    have c2 : col κ ((a : ℤ) - 1, (b : ℤ) - 1) = !col κ (0, (b : ℤ) - 1) := by
      simp only [col, ← decide_not, decide_eq_decide]; omega
    unfold cornerSum
    rw [c1, c2]
    simp only [one_mul]
    generalize col κ (0, 0) = p
    generalize col κ (0, (b : ℤ) - 1) = q
    revert p q; decide
  rw [h2] at h
  have h3 : ∀ t ∈ rect a b, phi T z κ (fun _ _ => 1) t =
      2 * ((if col κ t then 1 else -1) * (2 * ver T z t + hol T z t)) := by
    intro t ht
    rw [← nonhor hT hz hn (mem_rect.1 ht)]
    have := val_sum (T (cell t z)) (T (cell t (z + 1)))
    unfold phi vl
    simp only [one_mul]
    cases col κ t
    · rw [this.2]; simp; ring
    · rw [this.1]; simp
  rw [Finset.sum_congr rfl h3, ← Finset.mul_sum] at h
  omega

/-- Lemma 5 for any set of nodes with weights 0 and 1 that is closed under the flow. -/
lemma lemma5 (ha : 0 < a) (hb : 0 < b) (hae : Even a) (hT : Valid a b n T) (hz : 0 ≤ z)
    (hn : z + 1 < n) (r : Site → Bool → ℤ) (h01 : ∀ v s, r v s = 0 ∨ r v s = 1)
    (hcl : ∀ t, InR a b t → Cov T z t → ∀ k k' s, vl T z κ t k s = -1 → vl T z κ t k' s = 1 →
      r (t + k.off) s ≤ r (t + k'.off) s)
    (hbl : ∀ t, InR a b t → Vert T z t → col κ t = true → ∀ k s, vl T z κ t k s = 1 →
      r (t + k.off) s = 1)
    (hwh : ∀ t, InR a b t → Vert T z t → col κ t = false → ∀ k s, vl T z κ t k s = -1 →
      r (t + k.off) s = 0) :
    exc a b T z ≤ cornerSum a b κ r := by
  rw [← flux ha hb hT hz hn r]
  have h := balance (κ := κ) ha hb hae hT hz hn
  have : exc a b T z = ∑ t ∈ rect a b, ((2 * ver T z t - hol T z t) +
      (if col κ t then 1 else -1) * (2 * ver T z t + hol T z t)) := by
    rw [Finset.sum_add_distrib, h, add_zero]; rfl
  rw [this]
  refine Finset.sum_le_sum fun t ht => ?_
  rw [mem_rect] at ht
  have hnh := nonhor hT hz hn ht
  have r0 : ∀ v s, 0 ≤ r v s := fun v s => by rcases h01 v s with h | h <;> omega
  have r1 : ∀ v s, r v s ≤ 1 := fun v s => by rcases h01 v s with h | h <;> omega
  have hv0 : 0 ≤ ver T z t := by unfold ver; split <;> simp
  have hh0 : 0 ≤ hol T z t := by unfold hol; split <;> split <;> simp
  by_cases hc : Cov T z t
  · -- covered by two horizontal dominoes
    rw [hc.1, hc.2] at hnh
    simp only [if_true, add_zero] at hnh
    have e1 : ver T z t = 0 := by omega
    have e2 : hol T z t = 0 := by omega
    rw [e1, e2]
    simp only [mul_zero, sub_zero, add_zero]
    unfold phi
    rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun s _ => ?_
    rcases val_cov (col κ t) _ _ hc.1 hc.2 s with h0 | ⟨ki, ko, h0⟩
    · refine le_of_eq (Finset.sum_eq_zero fun k _ => ?_).symm
      rw [vl, h0 k, mul_zero]
    · have : ∀ k, r (t + k.off) s * vl T z κ t k s = (if k = ki then r (t + k.off) s else 0) -
          (if k = ko then r (t + k.off) s else 0) := by
        intro k; rw [vl, h0 k]; split <;> split <;> ring
      rw [Finset.sum_congr rfl fun k _ => this k, Finset.sum_sub_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
      by_cases hk : ki = ko
      · rw [hk]; simp
      · have := hcl t ht hc ko ki s (by rw [vl, h0 ko]; simp [Ne.symm hk])
          (by rw [vl, h0 ki]; simp [hk])
        omega
  · have hch : (T (cell t z)).hor = false ∨ (T (cell t (z + 1))).hor = false := by
      unfold Cov at hc
      by_contra h'
      simp only [not_or, Bool.not_eq_false] at h'
      exact hc h'
    have hs := val_sum (T (cell t z)) (T (cell t (z + 1)))
    rw [hnh] at hs
    by_cases hv : Vert T z t
    · have e1 : ver T z t = 1 := by unfold ver; rw [if_pos hv]
      have e2 : hol T z t = 0 := by
        have hu := (vert_up hT hz hn ht).1 hv
        unfold hol; rw [hu, hv]; simp
      rw [e1, e2] at hs ⊢
      cases hcol : col κ t
      · refine le_of_eq ?_
        simp only [Bool.false_eq_true, if_false]
        unfold phi
        symm
        refine (Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun s _ => ?_)
        rcases (val_deg (col κ t) (T (cell t z)) (T (cell t (z + 1))) k s).2.2 with h' | h' | h'
        · have := (val_charge (T (cell t z)) (T (cell t (z + 1))) k s hch).2
          rw [hcol] at h'; omega
        · rw [hwh t ht hv hcol k s h', zero_mul]
        · rw [vl, h', mul_zero]
      · simp only [if_true]
        refine le_of_eq ?_
        have : phi T z κ r t = ∑ k, ∑ s, val true (T (cell t z)) (T (cell t (z + 1))) k s := by
          unfold phi
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ => ?_
          rcases (val_deg (col κ t) (T (cell t z)) (T (cell t (z + 1))) k s).2.2 with h' | h' | h'
          · rw [hbl t ht hv hcol k s h', one_mul, vl, hcol]
          · have := (val_charge (T (cell t z)) (T (cell t (z + 1))) k s hch).1
            rw [hcol] at h'; omega
          · rw [vl, h', mul_zero, ← h', hcol]
        rw [this, hs.1]; norm_num
    · have e1 : ver T z t = 0 := by unfold ver; rw [if_neg hv]
      rw [e1] at hs ⊢
      cases hcol : col κ t
      · have : ∑ k, ∑ s, val false (T (cell t z)) (T (cell t (z + 1))) k s ≤ phi T z κ r t := by
          unfold phi
          refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun s _ => ?_
          have h' := (val_charge (T (cell t z)) (T (cell t (z + 1))) k s hch).2
          rw [vl, hcol]
          nlinarith [r0 (t + k.off) s, r1 (t + k.off) s]
        rw [hs.2] at this
        simp only [Bool.false_eq_true, if_false]
        linarith
      · have : 0 ≤ phi T z κ r t := by
          unfold phi
          refine Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun s _ => ?_
          have h' := (val_charge (T (cell t z)) (T (cell t (z + 1))) k s hch).1
          rw [vl, hcol]
          exact mul_nonneg (r0 _ _) h'
        simp only [if_true]
        linarith

end
end DominoBox
