import DominoBox.SlabThm

/-!
# Section 7: a tiling with the least number of verticals has none
-/

namespace DominoBox

/-- the arithmetic of section 7: `w i` is the number of verticals below floor `i` -/
lemma no_verticals {n : ℕ} (w : ℕ → ℤ) (h0 : ∀ i, 0 ≤ w i) (w0 : w 0 = 0) (wn : w n = 0)
    (conv : ∀ i, i + 3 ≤ n → w (i + 1) + w (i + 2) ≤ w i + w (i + 3))
    (first : 2 ≤ n → w 0 = 0 → w 2 = 0 → w 1 = 0) : ∀ i ≤ n, w i = 0 := by
  have mono : ∀ i, i + 2 ≤ n → w i ≤ w (i + 2) := by
    intro i
    induction i with
    | zero => intro _; rw [w0]; exact h0 _
    | succ i ih =>
      intro hi
      have := ih (by omega)
      have := conv i (by omega)
      have e : i + 1 + 2 = i + 3 := rfl
      rw [e]; omega
  have down : ∀ j, 2 * j ≤ n → w (n - 2 * j) = 0 := by
    intro j
    induction j with
    | zero => intro _; simpa using wn
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := mono (n - 2 * (j + 1)) (by omega)
      have e : n - 2 * (j + 1) + 2 = n - 2 * j := by omega
      rw [e, h1] at h2
      exact le_antisymm h2 (h0 _)
  have even : ∀ i ≤ n, (n - i) % 2 = 0 → w i = 0 := by
    intro i hi h
    have := down ((n - i) / 2) (by omega)
    have e : n - 2 * ((n - i) / 2) = i := by omega
    rwa [e] at this
  have const : ∀ i, i + 3 ≤ n → (n - i) % 2 = 1 → w (i + 2) = w i := by
    intro i hi h
    have h1 := even (i + 1) (by omega) (by omega)
    have h2 := even (i + 3) (by omega) (by omega)
    have h3 := conv i hi
    have h4 := mono i (by omega)
    omega
  have w1 : 1 ≤ n → w 1 = 0 := by
    intro h1
    by_cases hp : (n - 1) % 2 = 0
    · exact even 1 h1 hp
    · exact first (by omega) w0 (even 2 (by omega) (by omega))
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    match i, ih, hi with
    | 0, _, _ => exact w0
    | 1, _, hi => exact w1 hi
    | i + 2, ih, hi =>
      by_cases hp : (n - (i + 2)) % 2 = 0
      · exact even _ hi hp
      · rw [const i (by omega) (by omega)]; exact ih i (by omega) (by omega)

section
variable {a b n : ℕ} {T : Cell → Dir} {z κ : ℤ}

lemma ver_nonneg (T : Cell → Dir) (z : ℤ) (t : Site) : 0 ≤ ver T z t := by
  unfold ver; split <;> simp

lemma cnt_nonneg (T : Cell → Dir) (z : ℤ) : 0 ≤ cnt a b T z :=
  Finset.sum_nonneg fun t _ => ver_nonneg T z t

/-- moves in one slab do not change the verticals of other slabs -/
lemma off_vert (hT : Valid a b n T) {T' : Cell → Dir} (hT' : Valid a b n T') (ho : Off z T T')
    {i : ℤ} (hi : 0 ≤ i) (hn : i + 1 < n) (hne : i ≠ z) {t : Site} (ht : InR a b t) :
    Vert T' i t ↔ Vert T i t := by
  by_cases h : i = z + 1
  · rw [Vert, Vert, vert_up hT' hi hn ht, vert_up hT hi hn ht, ho t (i + 1) (by omega) (by omega)]
  · rw [Vert, Vert, ho t i hne h]

lemma off_cnt (hT : Valid a b n T) {T' : Cell → Dir} (hT' : Valid a b n T') (ho : Off z T T')
    {i : ℤ} (hi : 0 ≤ i) (hn : i + 1 < n) (hne : i ≠ z) : cnt a b T' i = cnt a b T i := by
  refine Finset.sum_congr rfl fun t ht => ?_
  unfold ver
  rw [if_congr (off_vert hT hT' ho hi hn hne (mem_rect.1 ht)) rfl rfl]

/-- number of verticals from floor `i - 1` to floor `i`, zero at the two ends of the box -/
noncomputable def lev (a b n : ℕ) (T : Cell → Dir) (i : ℕ) : ℤ :=
  if 1 ≤ i ∧ i < n then cnt a b T ((i : ℤ) - 1) else 0

/-- the holes of a slab are the verticals of the two neighbouring slabs -/
lemma exc_eq (hT : Valid a b n T) (i : ℕ) (hi : i + 2 ≤ n) :
    exc a b T i = 2 * lev a b n T (i + 1) - lev a b n T i - lev a b n T (i + 2) := by
  have h1 : lev a b n T (i + 1) = cnt a b T i := by
    unfold lev; rw [if_pos (by omega)]; congr 1; push_cast; ring
  have h2 : lev a b n T i = ∑ t ∈ rect a b, if T (cell t (i : ℤ)) = .D then 1 else 0 := by
    unfold lev
    split
    · refine Finset.sum_congr rfl fun t ht => ?_
      have := vert_up hT (z := (i : ℤ) - 1) (by omega) (by omega) (mem_rect.1 ht)
      rw [sub_add_cancel] at this
      unfold ver Vert
      simp only [this]
    · have hi0 : i = 0 := by omega
      subst hi0
      symm
      refine Finset.sum_eq_zero fun t ht => ?_
      rw [if_neg]
      intro h
      have := hT.inb (cell t 0) (inB_cell.2 ⟨mem_rect.1 ht, le_refl _, by omega⟩)
      simp only [Nat.cast_zero] at h
      rw [h] at this
      simp [InB, cell, Dir.vec] at this
  have h3 : lev a b n T (i + 2) = ∑ t ∈ rect a b, if T (cell t ((i : ℤ) + 1)) = .U then 1 else 0 := by
    unfold lev
    split
    · have e : (((i + 2 : ℕ) : ℤ) - 1) = (i : ℤ) + 1 := by push_cast; ring
      rw [e]; rfl
    · symm
      refine Finset.sum_eq_zero fun t ht => ?_
      rw [if_neg]
      intro h
      have := hT.inb (cell t ((i : ℤ) + 1)) (inB_cell.2 ⟨mem_rect.1 ht, by omega, by omega⟩)
      rw [h, cell_U, inB_cell] at this
      omega
  rw [h1, h2, h3]
  unfold exc cnt hol
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  ring

lemma exc_dvd (ha : 0 < a) (hb : 0 < b) (hae : Even a) (hT : Valid a b n T) (hz : 0 ≤ z)
    (hn : z + 1 < n) : (2 : ℤ) ∣ exc a b T z ∧
      ((∀ t ∈ rect a b, hol T z t = 0) → (4 : ℤ) ∣ exc a b T z) := by
  have h := balance (κ := 0) ha hb hae hT hz hn
  have e : exc a b T z = ∑ t ∈ rect a b, ((2 * ver T z t - hol T z t) +
      (if col 0 t then 1 else -1) * (2 * ver T z t + hol T z t)) := by
    rw [Finset.sum_add_distrib, h, add_zero]; rfl
  constructor
  · rw [e]
    refine Finset.dvd_sum fun t _ => ?_
    split
    · exact ⟨2 * ver T z t, by ring⟩
    · exact ⟨- hol T z t, by ring⟩
  · intro h0
    rw [e]
    refine Finset.dvd_sum fun t ht => ?_
    rw [h0 t ht]
    split
    · exact ⟨ver T z t, by ring⟩
    · exact ⟨0, by ring⟩

noncomputable def total (a b n : ℕ) (T : Cell → Dir) : ℤ := ∑ i ∈ Finset.range (n - 1), cnt a b T i

lemma total_congr {T' : Cell → Dir} (hT : Valid a b n T) (hT' : Valid a b n T')
    (ho : Off z T T') (hz : 0 ≤ z) (hn : z + 1 < n) :
    total a b n T' - cnt a b T' z = total a b n T - cnt a b T z := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hz
  have hm : m ∈ Finset.range (n - 1) := by rw [Finset.mem_range]; omega
  unfold total
  rw [← Finset.add_sum_erase _ _ hm, ← Finset.add_sum_erase _ _ hm]
  have : ∑ i ∈ (Finset.range (n - 1)).erase m, cnt a b T' i =
      ∑ i ∈ (Finset.range (n - 1)).erase m, cnt a b T i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_erase, Finset.mem_range] at hi
    exact off_cnt hT hT' ho (by omega) (by omega) (by exact_mod_cast hi.1)
  rw [this]; simp

/-- the least total number of verticals among all tilings that can be reached -/
def Least (a b n : ℕ) (T : Cell → Dir) : Prop :=
  Valid a b n T ∧ ∀ T', Valid a b n T' → Reach a b n T T' → total a b n T ≤ total a b n T'

lemma exists_least (hT : Valid a b n T) : ∃ T', Reach a b n T T' ∧ Least a b n T' := by
  classical
  have h : ∃ k : ℕ, ∃ T', Valid a b n T' ∧ Reach a b n T T' ∧ total a b n T' = k := by
    have : 0 ≤ total a b n T := Finset.sum_nonneg fun i _ => cnt_nonneg T i
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le this
    exact ⟨k, T, hT, Reach.refl _, hk⟩
  obtain ⟨T', h1, h2, h3⟩ := Nat.find_spec h
  refine ⟨T', h2, h1, fun T'' h4 h5 => ?_⟩
  have : 0 ≤ total a b n T'' := Finset.sum_nonneg fun i _ => cnt_nonneg T'' i
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le this
  rw [h3, hk]
  exact_mod_cast Nat.find_min' h ⟨T'', h4, h2.trans h5, hk⟩

lemma Least.not_red (h : Least a b n T) (hz : 0 ≤ z) (hn : z + 1 < n) : ¬ Red a b n T z := by
  rintro ⟨T', h1, h2, h3, h4⟩
  have := h.2 T' h1 h2
  have := total_congr h.1 h1 h3 hz hn
  omega

/-- after a corner move the tiling is still least and has the same counts -/
lemma Least.mv (h : Least a b n T) (hz : 0 ≤ z) (hn : z + 1 < n) {c : Site}
    (hm : Mv a b n T z c) : ∃ T', Least a b n T' ∧ Off z T T' ∧ Vert T' z c ∧
      ∀ i : ℤ, 0 ≤ i → i + 1 < n → cnt a b T' i = cnt a b T i := by
  obtain ⟨T', h1, h2, h3, h4, h5⟩ := hm
  have h6 := total_congr h.1 h1 h3 hz hn
  refine ⟨T', ⟨h1, fun T'' h7 h8 => ?_⟩, h3, h5, fun i hi hi' => ?_⟩
  · have := h.2 T'' h7 (h2.trans h8); omega
  · by_cases e : i = z
    · rw [e, h4]
    · exact off_cnt h.1 h1 h3 hi hi' e

lemma exc_congr {T' : Cell → Dir} (hT : Valid a b n T) (hT' : Valid a b n T')
    (h : ∀ i : ℤ, 0 ≤ i → i + 1 < n → cnt a b T' i = cnt a b T i) (hz : 0 ≤ z) (hn : z + 1 < n) :
    exc a b T' z = exc a b T z := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hz
  have hl : ∀ i, lev a b n T' i = lev a b n T i := by
    intro i; unfold lev
    split
    · exact h _ (by omega) (by omega)
    · rfl
  have e1 := exc_eq hT m (by omega)
  have e2 := exc_eq hT' m (by omega)
  rw [e1, e2, hl, hl, hl]

lemma IsCorner.inR (ha : 0 < a) (hb : 0 < b) {c : Site} (h : IsCorner a b c) : InR a b c := by
  obtain ⟨x, y⟩ := c
  obtain ⟨h1, h2⟩ := h
  simp only at h1 h2
  simp only [InR]
  omega

lemma col_swap (c : Site) : col 1 c = !col 0 c := by
  simp only [col, ← decide_not, decide_eq_decide]; omega

/-- **The claim of section 7.** Two neighbouring slabs cannot both profit from the corners. -/
theorem claim (ha : 0 < a) (hb : 0 < b) (hae : Even a) (h : Least a b n T) (hz : 0 ≤ z)
    (hn : z + 2 < n) : exc a b T z + exc a b T (z + 1) ≤ 0 := by
  have f1 := (slab ha hb hae h.1 hz (by omega) 0).resolve_left (h.not_red hz (by omega))
  have f2 := (slab ha hb hae h.1 (z := z + 1) (by omega) (by omega) 0).resolve_left
    (h.not_red (by omega) (by omega))
  have d1 := (exc_dvd ha hb hae h.1 hz (by omega)).1
  have d2 := (exc_dvd ha hb hae h.1 (z := z + 1) (by omega) (by omega)).1
  by_contra hpos
  have cases : (exc a b T z = 2 ∧ 0 ≤ exc a b T (z + 1)) ∨
      (exc a b T (z + 1) = 2 ∧ 0 ≤ exc a b T z) := by omega
  rcases cases with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · obtain ⟨c, hc, hcol, hm⟩ := f1.2.2 (Or.inl e1)
    obtain ⟨T1, l1, -, v1, s1⟩ := h.mv hz (by omega) hm
    have hcR : InR a b c := hc.inR ha hb
    have hole1 : Hole T1 (z + 1) c := Or.inl ((vert_up l1.1 hz (by omega) hcR).1 v1)
    have g := (slab ha hb hae l1.1 (z := z + 1) (by omega) (by omega) 1).resolve_left
      (l1.not_red (by omega) (by omega))
    obtain ⟨c', hc', hcol', hm'⟩ := g.2.2 (Or.inr
      ⟨by rw [exc_congr h.1 l1.1 s1 (by omega) (by omega)]; exact e2,
        c, hc, by rw [col_swap, hcol]; rfl, hole1⟩)
    obtain ⟨T2, l2, -, v2, s2⟩ := l1.mv (z := z + 1) (by omega) (by omega) hm'
    have g2 := (slab ha hb hae l2.1 hz (by omega) 0).resolve_left (l2.not_red hz (by omega))
    refine g2.2.1 ?_ c' hc' ?_ (Or.inr v2)
    · rw [exc_congr l1.1 l2.1 s2 hz (by omega), exc_congr h.1 l1.1 s1 hz (by omega), e1]
    · rw [col_swap] at hcol'; simpa using hcol'
  · obtain ⟨c, hc, hcol, hm⟩ := f2.2.2 (Or.inl e1)
    obtain ⟨T1, l1, -, v1, s1⟩ := h.mv (z := z + 1) (by omega) (by omega) hm
    have hole1 : Hole T1 z c := Or.inr v1
    have g := (slab ha hb hae l1.1 hz (by omega) 1).resolve_left (l1.not_red hz (by omega))
    obtain ⟨c', hc', hcol', hm'⟩ := g.2.2 (Or.inr
      ⟨by rw [exc_congr h.1 l1.1 s1 hz (by omega)]; exact e2,
        c, hc, by rw [col_swap, hcol]; rfl, hole1⟩)
    obtain ⟨T2, l2, -, v2, s2⟩ := l1.mv hz (by omega) hm'
    have hcR : InR a b c' := hc'.inR ha hb
    have g2 := (slab ha hb hae l2.1 (z := z + 1) (by omega) (by omega) 0).resolve_left
      (l2.not_red (by omega) (by omega))
    refine g2.2.1 ?_ c' hc' ?_ (Or.inl ((vert_up l2.1 hz (by omega) hcR).1 v2))
    · rw [exc_congr l1.1 l2.1 s2 (by omega) (by omega),
        exc_congr h.1 l1.1 s1 (by omega) (by omega), e1]
    · rw [col_swap] at hcol'; simpa using hcol'

/-- Every tiling is joined to one without vertical dominoes. -/
theorem flatten (ha : 0 < a) (hb : 0 < b) (hae : Even a) (hT : Valid a b n T) :
    ∃ T', Valid a b n T' ∧ Reach a b n T T' ∧ ∀ c, InB a b n c → T' c ≠ .U ∧ T' c ≠ .D := by
  obtain ⟨T', hR, hL⟩ := exists_least hT
  refine ⟨T', hL.1, hR, ?_⟩
  have hw := no_verticals (n := n) (lev a b n T')
    (fun i => by unfold lev; split; exacts [cnt_nonneg _ _, le_refl _])
    (by unfold lev; simp) (by unfold lev; simp) (by
      intro i hi
      have h1 := claim ha hb hae hL (z := i) (by omega) (by omega)
      have e1 := exc_eq hL.1 i (by omega)
      have e2 := exc_eq hL.1 (i + 1) (by omega)
      push_cast at e2
      rw [e1, e2] at h1
      have a1 : i + 1 + 1 = i + 2 := rfl
      have a2 : i + 1 + 2 = i + 3 := rfl
      rw [a1, a2] at h1
      omega) (by
      intro h2 w0 w2
      have e1 := exc_eq hL.1 0 (by omega)
      simp only [Nat.cast_zero, zero_add] at e1
      rw [w0, w2] at e1
      have f1 := (slab ha hb hae hL.1 (z := 0) (le_refl _) (by omega) 0).resolve_left
        (hL.not_red (le_refl _) (by omega))
      have hh : ∀ t ∈ rect a b, hol T' 0 t = 0 := by
        have hs : ∑ t ∈ rect a b, hol T' 0 t = 0 := by
          have : exc a b T' 0 = 2 * cnt a b T' 0 - ∑ t ∈ rect a b, hol T' 0 t := by
            unfold exc cnt; rw [Finset.sum_sub_distrib, Finset.mul_sum]
          have l1 : lev a b n T' 1 = cnt a b T' 0 := by unfold lev; rw [if_pos (by omega)]; simp
          rw [l1] at e1; omega
        exact (Finset.sum_eq_zero_iff_of_nonneg fun t _ => by
          unfold hol; split <;> split <;> simp).1 hs
      have h4 := (exc_dvd ha hb hae hL.1 (z := 0) (le_refl _) (by omega)).2 hh
      have h0 : 0 ≤ lev a b n T' 1 := by unfold lev; split; exacts [cnt_nonneg _ _, le_refl _]
      have h5 := f1.1
      omega)
  have hU : ∀ c, InB a b n c → T' c ≠ .U := by
    intro c hc h
    obtain ⟨t, z, rfl⟩ := cell_surj c
    have h1 := hL.1.inb _ hc
    rw [h, cell_U] at h1
    rw [inB_cell] at hc h1
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hc.2.1
    have h2 := hw (m + 1) (by omega)
    unfold lev at h2
    rw [if_pos (by omega)] at h2
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun t _ => ver_nonneg T' _ t).1 h2 t
      (mem_rect.2 hc.1)
    have h4 : ver T' (((m + 1 : ℕ) : ℤ) - 1) t = 1 := by
      unfold ver
      refine if_pos ?_
      have e : (((m + 1 : ℕ) : ℤ) - 1) = Int.ofNat m := by push_cast; simp
      rw [e]; exact h
    rw [h4] at h3
    simp at h3
  refine fun c hc => ⟨hU c hc, fun h => ?_⟩
  have h1 := hL.1.inb _ hc
  have h2 := hL.1.symm _ hc
  rw [h] at h1 h2
  exact hU _ h1 h2

end
end DominoBox
