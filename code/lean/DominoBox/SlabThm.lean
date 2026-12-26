import DominoBox.Prop6

/-!
# Proposition 6: a slab with the least number of verticals
-/

namespace DominoBox

def IsCorner (a b : ℤ) (c : Site) : Prop := (c.1 = 0 ∨ c.1 = a - 1) ∧ (c.2 = 0 ∨ c.2 = b - 1)

/-- `c` is the only site at the vertex `v` -/
def Only (a b : ℤ) (v c : Site) : Prop :=
  InR a b c ∧ ∀ t (k : Corner), InR a b t → v = t + k.off → t = c

def Off (z : ℤ) (T T' : Cell → Dir) : Prop :=
  ∀ t i, i ≠ z → i ≠ z + 1 → T' (cell t i) = T (cell t i)

/-- the number of verticals of the slab can be lowered by moves in the slab -/
def Red (a b n : ℕ) (T : Cell → Dir) (z : ℤ) : Prop :=
  ∃ T', Valid a b n T' ∧ Reach a b n T T' ∧ Off z T T' ∧ cnt a b T' z = cnt a b T z - 2

/-- moves in the slab lead to a vertical on `c`, with the same number of verticals -/
def Mv (a b n : ℕ) (T : Cell → Dir) (z : ℤ) (c : Site) : Prop :=
  ∃ T', Valid a b n T' ∧ Reach a b n T T' ∧ Off z T T' ∧ cnt a b T' z = cnt a b T z ∧ Vert T' z c

section
variable {a b n : ℕ} {T : Cell → Dir} {z κ : ℤ}

lemma not_hole (hT : Valid a b n T) (hz : 0 ≤ z) (hn : z + 1 < n) {t : Site} (ht : InR a b t)
    (h : Vert T z t) : ¬ Hole T z t := by
  have h2 := (vert_up hT hz hn ht).1 h
  rw [Hole, h, h2]; simp

lemma cov_not_hole {t : Site} (h : Cov T z t) : ¬ Hole T z t := by
  rintro (h' | h')
  · have := h.1; rw [h'] at this; simp [Dir.hor] at this
  · have := h.2; rw [h'] at this; simp [Dir.hor] at this

lemma cov_not_vert {t : Site} (h : Cov T z t) : ¬ Vert T z t := by
  intro h'
  have := h.1; rw [h'] at this; simp [Dir.hor] at this

/-- a path from a black vertical to a white vertical removes both -/
lemma red_of_path (hT : Valid a b n T) (hz : 0 ≤ z) (hn : z + 1 < n) {y : Site} (hy : InR a b y)
    (hc : col κ y = false) (hv : Vert T z y) {m : Node} (hr : Rch a b T z κ m)
    (hE : Ent T z κ y m) : Red a b n T z := by
  obtain ⟨x, t, r, hg, hxv, hxc, hl⟩ := good_path hT hz hn hy (fun _ => hv) hr hE
  obtain ⟨T', r'⟩ := exec hz hn (t :: r) x T hT hg (fun _ => hxv)
  refine ⟨T', r'.valid, r'.reach, r'.fr.1, ?_⟩
  have hxy : x ≠ y := by rintro rfl; rw [hc] at hxc; simp at hxc
  have e : ∀ s, ver T' z s = ver T z s - (if s = x then 1 else 0) - (if s = y then 1 else 0) := by
    intro s
    classical
    unfold ver
    rw [if_congr (r'.vert s) rfl rfl]
    unfold After
    rw [dif_neg (List.cons_ne_nil _ _), hl]
    by_cases h1 : s = x
    · subst h1; simp [hxc, hxv, hxy]
    · by_cases h2 : s = y
      · subst h2; simp [h1, hc, hv]
      · simp [h1, h2]
  unfold cnt
  rw [Finset.sum_congr rfl fun s _ => e s, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (mem_rect.2 hg.inR), if_pos (mem_rect.2 hy)]
  ring

/-- a line that ends in the box corner of a black site puts a vertical on that site -/
lemma mv_of_reach (hT : Valid a b n T) (hz : 0 ≤ z) (hn : z + 1 < n) {v c : Site}
    (ho : Only a b v c) (hc : col κ c = true) {s : Bool} (hr : Rch a b T z κ (v, s)) :
    Mv a b n T z c := by
  obtain ⟨x, m0, hx, hv, hxc, hL, hp⟩ := id hr
  rcases Relation.ReflTransGen.cases_tail hp with rfl | ⟨m, hp', -, t, ht, hcov, hE, k', e, -⟩
  · obtain ⟨k, e, -⟩ := hL
    have := ho.2 x k hx e
    subst this
    exact ⟨T, hT, Reach.refl _, fun _ _ _ _ => rfl, rfl, hv⟩
  · have := ho.2 t k' ht e
    subst this
    obtain ⟨x, u, r, hg, hxv, hxc, hl⟩ := good_path hT hz hn ht
      (fun h => by rw [hc] at h; simp at h) ⟨x, m0, hx, hv, hxc, hL, hp'⟩ hE
    obtain ⟨T', r'⟩ := exec hz hn (u :: r) x T hT hg (fun _ => hxv)
    have hnv := cov_not_vert hcov
    have hxy : x ≠ t := by rintro rfl; exact hnv hxv
    have hv' : Vert T' z t := by
      rw [r'.vert]; unfold After
      rw [dif_neg (List.cons_ne_nil _ _), hl]; simp [hxy.symm, hc]
    refine ⟨T', r'.valid, r'.reach, r'.fr.1, ?_, hv'⟩
    have e : ∀ s, ver T' z s = ver T z s - (if s = x then 1 else 0) + (if s = t then 1 else 0) := by
      intro s
      classical
      unfold ver
      rw [if_congr (r'.vert s) rfl rfl]
      unfold After
      rw [dif_neg (List.cons_ne_nil _ _), hl]
      by_cases h1 : s = x
      · subst h1; simp [hxc, hxv, hxy]
      · by_cases h2 : s = t
        · subst h2; simp [h1, hc, hnv]
        · simp [h1, h2]
    unfold cnt
    rw [Finset.sum_congr rfl fun s _ => e s, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (mem_rect.2 hg.inR), if_pos (mem_rect.2 ht)]
    ring

/-- what one box corner contributes to the bound -/
lemma corner_term (hT : Valid a b n T) (hz : 0 ≤ z) (hn : z + 1 < n) {v c : Site}
    (ho : Only a b v c) (τ : Bool) (r : Site → Bool → ℤ)
    (h01 : ∀ v s, r v s = 0 ∨ r v s = 1)
    (hr : ∀ s, r v s = 1 ↔ (Rch a b T z κ (v, s) ∨ (col κ c = false ∧ Hole T z c))) :
    let w := ∑ s, r v s * endv (col κ c) τ 0 0 s
    (col κ c = true → w ≤ 1 ∧ (0 < w → Mv a b n T z c)) ∧
    (col κ c = false → w ≤ 0 ∧ (Hole T z c → w ≤ -1)) := by
  intro w
  have e1 : ∀ τ s : Bool, endv true τ 0 0 s = if s = τ then 1 else 0 := by decide
  have e2 : ∀ τ s : Bool, endv false τ 0 0 s = if s = !τ then -1 else 0 := by decide
  constructor
  · intro hc
    have hw : w = r v τ := by
      simp only [w, hc, e1, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [hw]
    rcases h01 v τ with h | h
    · rw [h]; simp
    · refine ⟨h.le, fun _ => ?_⟩
      rcases (hr τ).1 h with h' | h'
      · exact mv_of_reach hT hz hn ho hc h'
      · rw [hc] at h'; simp at h'
  · intro hc
    have hw : w = - r v (!τ) := by
      simp only [w, hc, e2, mul_ite, mul_neg, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
    rw [hw]
    refine ⟨by rcases h01 v (!τ) with h | h <;> omega, fun hh => ?_⟩
    rw [(hr (!τ)).2 (Or.inr ⟨hc, hh⟩)]

/-- **Proposition 6.** Either the number of verticals of the slab can be lowered, or F1 to F3 hold.
The statement is for one colouring `κ`; the other colouring gives the other half. -/
theorem slab (ha : 0 < a) (hb : 0 < b) (hae : Even a) (hT : Valid a b n T) (hz : 0 ≤ z)
    (hn : z + 1 < n) (κ : ℤ) : Red a b n T z ∨
    (exc a b T z ≤ 2 ∧
      (exc a b T z = 2 → ∀ c, IsCorner a b c → col κ c = false → ¬ Hole T z c) ∧
      ((exc a b T z = 2 ∨ (0 ≤ exc a b T z ∧ ∃ c, IsCorner a b c ∧ col κ c = false ∧ Hole T z c)) →
        ∃ c, IsCorner a b c ∧ col κ c = true ∧ Mv a b n T z c)) := by
  classical
  by_cases hred : Red a b n T z
  · exact Or.inl hred
  right
  set r : Site → Bool → ℤ := fun v s =>
    if Rch a b T z κ (v, s) ∨ ∃ c, Only a b v c ∧ col κ c = false ∧ Hole T z c then 1 else 0 with hrdef
  have h01 : ∀ v s, r v s = 0 ∨ r v s = 1 := by
    intro v s; rw [hrdef]; simp only; split <;> simp
  have hr1 : ∀ v s, r v s = 1 ↔
      (Rch a b T z κ (v, s) ∨ ∃ c, Only a b v c ∧ col κ c = false ∧ Hole T z c) := by
    intro v s; rw [hrdef]; simp only; split <;> simp_all
  have hro : ∀ v c, Only a b v c → (∃ k : Corner, v = c + k.off) → ∀ s, r v s = 1 ↔
      (Rch a b T z κ (v, s) ∨ (col κ c = false ∧ Hole T z c)) := by
    rintro v c ho ⟨k, e⟩ s
    rw [hr1]
    refine or_congr Iff.rfl ⟨?_, fun h => ⟨c, ho, h⟩⟩
    rintro ⟨c', ho', h⟩
    rwa [← ho'.2 c k ho.1 e] at h
  have key := lemma5 (κ := κ) ha hb hae hT hz hn r h01 ?_ ?_ ?_
  rotate_left
  · intro t ht hcov k k' s h1 h2
    rcases h01 (t + k.off) s with h | h
    · rcases h01 (t + k'.off) s with h' | h' <;> omega
    · rcases (hr1 _ _).1 h with ⟨x, m0, a1, a2, a3, a4, a5⟩ | ⟨c, ho, -, hh⟩
      · refine le_of_eq (h.trans ((hr1 _ _).2 (Or.inl ⟨x, m0, a1, a2, a3, a4, a5.tail ?_⟩)).symm)
        exact ⟨rfl, t, ht, hcov, ⟨k, rfl, h1⟩, ⟨k', rfl, h2⟩⟩
      · have := ho.2 t k ht rfl
        subst this; exact absurd hh (cov_not_hole hcov)
  · intro t ht hv hc k s h1
    exact (hr1 _ _).2 (Or.inl ⟨t, (t + k.off, s), ht, hv, hc, ⟨k, rfl, h1⟩, Relation.ReflTransGen.refl⟩)
  · intro t ht hv hc k s h1
    rcases h01 (t + k.off) s with h | h
    · exact h
    · exfalso
      rcases (hr1 _ _).1 h with h' | ⟨c, ho, -, hh⟩
      · exact hred (red_of_path hT hz hn ht hc hv h' ⟨k, rfl, h1⟩)
      · have := ho.2 t k ht rfl
        subst this; exact not_hole hT hz hn ht hv hh
  -- the four corners
  have only : ∀ (v c : Site), InR a b c → (∀ t (k : Corner), InR a b t → v = t + k.off → t = c) →
      Only a b v c := fun v c h h' => ⟨h, h'⟩
  have o1 : Only a b (0, 0) (0, 0) := by
    refine ⟨by simp [InR, ha, hb], ?_⟩
    rintro ⟨x, y⟩ k ht e
    simp only [InR] at ht
    cases k <;> simp [Corner.off, Prod.ext_iff] at e ⊢ <;> omega
  have o2 : Only a b ((a : ℤ), 0) ((a : ℤ) - 1, 0) := by
    refine ⟨by simp only [InR]; omega, ?_⟩
    rintro ⟨x, y⟩ k ht e
    simp only [InR] at ht
    cases k <;> simp [Corner.off, Prod.ext_iff] at e ⊢ <;> omega
  have o3 : Only a b (0, (b : ℤ)) (0, (b : ℤ) - 1) := by
    refine ⟨by simp only [InR]; omega, ?_⟩
    rintro ⟨x, y⟩ k ht e
    simp only [InR] at ht
    cases k <;> simp [Corner.off, Prod.ext_iff] at e ⊢ <;> omega
  have o4 : Only a b ((a : ℤ), (b : ℤ)) ((a : ℤ) - 1, (b : ℤ) - 1) := by
    refine ⟨by simp only [InR]; omega, ?_⟩
    rintro ⟨x, y⟩ k ht e
    simp only [InR] at ht
    cases k <;> simp [Corner.off, Prod.ext_iff] at e ⊢ <;> omega
  have k1 : IsCorner a b (0, 0) := ⟨Or.inl rfl, Or.inl rfl⟩
  have k2 : IsCorner a b ((a : ℤ) - 1, 0) := ⟨Or.inr rfl, Or.inl rfl⟩
  have k3 : IsCorner a b (0, (b : ℤ) - 1) := ⟨Or.inl rfl, Or.inr rfl⟩
  have k4 : IsCorner a b ((a : ℤ) - 1, (b : ℤ) - 1) := ⟨Or.inr rfl, Or.inr rfl⟩
  have w1 := corner_term hT hz hn o1 true r h01 (hro _ _ o1 ⟨.SW, by simp [Corner.off]⟩)
  have w2 := corner_term hT hz hn o2 false r h01 (hro _ _ o2 ⟨.SE, by simp [Corner.off]⟩)
  have w3 := corner_term hT hz hn o3 false r h01 (hro _ _ o3 ⟨.NW, by simp [Corner.off]⟩)
  have w4 := corner_term hT hz hn o4 true r h01 (hro _ _ o4 ⟨.NE, by simp [Corner.off]⟩)
  obtain ⟨m, hm⟩ := hae
  have c1 : col κ ((a : ℤ) - 1, 0) = !col κ (0, 0) := by
    simp only [col, ← decide_not, decide_eq_decide]; omega
  have c2 : col κ ((a : ℤ) - 1, (b : ℤ) - 1) = !col κ (0, (b : ℤ) - 1) := by
    simp only [col, ← decide_not, decide_eq_decide]; omega
  have hsum : cornerSum a b κ r =
      ∑ s, r (0, 0) s * endv (col κ (0, 0)) true 0 0 s +
      ∑ s, r ((a : ℤ), 0) s * endv (col κ ((a : ℤ) - 1, 0)) false 0 0 s +
      ∑ s, r (0, (b : ℤ)) s * endv (col κ (0, (b : ℤ) - 1)) false 0 0 s +
      ∑ s, r ((a : ℤ), (b : ℤ)) s * endv (col κ ((a : ℤ) - 1, (b : ℤ) - 1)) true 0 0 s := by
    unfold cornerSum
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [hsum] at key
  simp only at w1 w2 w3 w4
  have allc : ∀ c, IsCorner a b c → c = (0, 0) ∨ c = ((a : ℤ) - 1, 0) ∨ c = (0, (b : ℤ) - 1) ∨
      c = ((a : ℤ) - 1, (b : ℤ) - 1) := by
    rintro ⟨x, y⟩ ⟨h1 | h1, h2 | h2⟩ <;> simp only at h1 h2 <;> subst h1 <;> subst h2 <;> simp
  generalize (∑ s, r (0, 0) s * endv (col κ (0, 0)) true 0 0 s) = W1 at *
  generalize (∑ s, r ((a : ℤ), 0) s * endv (col κ ((a : ℤ) - 1, 0)) false 0 0 s) = W2 at *
  generalize (∑ s, r (0, (b : ℤ)) s * endv (col κ (0, (b : ℤ) - 1)) false 0 0 s) = W3 at *
  generalize (∑ s, r ((a : ℤ), (b : ℤ)) s *
    endv (col κ ((a : ℤ) - 1, (b : ℤ) - 1)) true 0 0 s) = W4 at *
  -- a bound for each corner in both colours
  have pair : ∀ {c c' : Site} {W W' : ℤ}, col κ c' = !col κ c → IsCorner a b c → IsCorner a b c' →
      ((col κ c = true → W ≤ 1 ∧ (0 < W → Mv a b n T z c)) ∧
        (col κ c = false → W ≤ 0 ∧ (Hole T z c → W ≤ -1))) →
      ((col κ c' = true → W' ≤ 1 ∧ (0 < W' → Mv a b n T z c')) ∧
        (col κ c' = false → W' ≤ 0 ∧ (Hole T z c' → W' ≤ -1))) →
      W + W' ≤ 1 ∧ ((col κ c = false ∧ Hole T z c) ∨ (col κ c' = false ∧ Hole T z c') → W + W' ≤ 0) ∧
        ((∃ c, IsCorner a b c ∧ col κ c = true ∧ Mv a b n T z c) ∨ (W + W' ≤ 0 ∧
          ((col κ c = false ∧ Hole T z c) ∨ (col κ c' = false ∧ Hole T z c') → W + W' ≤ -1))) := by
    intro c c' W W' hcc hk hk' hw hw'
    cases h : col κ c
    · rw [h, Bool.not_false] at hcc
      obtain ⟨u1, u2⟩ := hw.2 h
      obtain ⟨u3, u4⟩ := hw'.1 hcc
      have u5 : (false = false ∧ Hole T z c) ∨ (col κ c' = false ∧ Hole T z c') → W ≤ -1 := by
        rintro (⟨-, h'⟩ | ⟨h', -⟩)
        · exact u2 h'
        · rw [hcc] at h'; simp at h'
      refine ⟨by omega, fun h' => by have := u5 h'; omega, ?_⟩
      by_cases h0 : 0 < W'
      · exact Or.inl ⟨c', hk', hcc, u4 h0⟩
      · exact Or.inr ⟨by omega, fun h' => by have := u5 h'; omega⟩
    · rw [h, Bool.not_true] at hcc
      obtain ⟨u1, u2⟩ := hw.1 h
      obtain ⟨u3, u4⟩ := hw'.2 hcc
      have u5 : (true = false ∧ Hole T z c) ∨ (col κ c' = false ∧ Hole T z c') → W' ≤ -1 := by
        rintro (⟨h', -⟩ | ⟨-, h'⟩)
        · simp at h'
        · exact u4 h'
      refine ⟨by omega, fun h' => by have := u5 h'; omega, ?_⟩
      by_cases h0 : 0 < W
      · exact Or.inl ⟨c, hk, h, u2 h0⟩
      · exact Or.inr ⟨by omega, fun h' => by have := u5 h'; omega⟩
  obtain ⟨p1, p2, p3⟩ := pair c1 k1 k2 w1 w2
  obtain ⟨q1, q2, q3⟩ := pair c2 k3 k4 w3 w4
  refine ⟨by omega, fun h c hc h1 h2 => ?_, fun h => ?_⟩
  · rcases allc c hc with rfl | rfl | rfl | rfl
    · have := p2 (Or.inl ⟨h1, h2⟩); omega
    · have := p2 (Or.inr ⟨h1, h2⟩); omega
    · have := q2 (Or.inl ⟨h1, h2⟩); omega
    · have := q2 (Or.inr ⟨h1, h2⟩); omega
  · rcases p3 with p3 | ⟨p3, p4⟩
    · exact p3
    rcases q3 with q3 | ⟨q3, q4⟩
    · exact q3
    exfalso
    rcases h with h | ⟨h0, c, hc, h1, h2⟩
    · omega
    · rcases allc c hc with rfl | rfl | rfl | rfl
      · have := p4 (Or.inl ⟨h1, h2⟩); omega
      · have := p4 (Or.inr ⟨h1, h2⟩); omega
      · have := q4 (Or.inl ⟨h1, h2⟩); omega
      · have := q4 (Or.inr ⟨h1, h2⟩); omega

end
end DominoBox
