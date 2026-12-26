import DominoBox.Moves

/-! # `birth` and `step` -/

namespace DominoBox
section
variable {a b n : ℕ} {T : Cell → Dir} {z : ℤ}

lemma Res.trans {l : List Site} {T' T'' : Cell → Dir} {P Q : Site → Prop}
    (h : Res a b n z l T T' P) (h' : Res a b n z l T' T'' Q) : Res a b n z l T T'' Q :=
  ⟨h'.valid, h.reach.trans h'.reach, h.fr.trans h'.fr, h'.vert⟩

lemma Res.congr {l : List Site} {T' : Cell → Dir} {P Q : Site → Prop}
    (h : Res a b n z l T T' P) (hPQ : ∀ s, P s ↔ Q s) : Res a b n z l T T' Q :=
  ⟨h.valid, h.reach, h.fr, fun s => (h.vert s).trans (hPQ s)⟩

lemma Res.refl (hT : Valid a b n T) (l : List Site) : Res a b n z l T T (Vert T z) :=
  ⟨hT, Reach.refl _, Fr.refl _ _ _, fun _ => Iff.rfl⟩

lemma perp_ne {d e : Dir} (h : d.perp e = true) : d ≠ e ∧ d ≠ e.opp := by
  revert h; cases d <;> cases e <;> decide

/-- Two neighbouring sites `t`, `t + d` whose dominoes all stay in one 2×2×2 block get verticals. -/
lemma birth (hT : Valid a b n T) (hz : 0 ≤ z) (hn : z + 1 < n) {l : List Site} {t : Site}
    {d e : Dir} (hd : d.hor = true) (he : e.hor = true) (hp : e.perp d = true)
    (ht : InR a b t) (ht' : InR a b (t + d.sh)) (hl : t ∈ l) (hl' : t + d.sh ∈ l)
    (h1 : ∀ i, i = z ∨ i = z + 1 → T (cell t i) = d ∨ T (cell t i) = e)
    (h2 : ∀ i, i = z ∨ i = z + 1 → T (cell (t + d.sh) i) = d.opp ∨ T (cell (t + d.sh) i) = e) :
    ∃ T', Res a b n z l T T' (fun s => Vert T z s ∨ s = t ∨ s = t + d.sh) := by
  -- one floor
  have key : ∀ {S : Cell → Dir}, Valid a b n S → ∀ i : ℤ, 0 ≤ i ∧ i < n → i = z ∨ i = z + 1 →
      (S (cell t i) = d ∨ S (cell t i) = e) →
      (S (cell (t + d.sh) i) = d.opp ∨ S (cell (t + d.sh) i) = e) →
      ∃ S', Res a b n z l S S' (Vert S z) ∧ S' (cell t i) = d ∧
        ∀ s j, j ≠ i → S' (cell s j) = S (cell s j) := by
    intro S hS i hi hiz g1 g2
    rcases g1 with g1 | g1
    · exact ⟨S, Res.refl hS l, g1, fun _ _ _ => rfl⟩
    rcases g2 with g2 | g2
    · exfalso
      have := (partner hS hi ht' (by rw [g2]; exact hor_opp hd)).2
      rw [g2, sh_opp, add_neg_cancel_right, g1, Dir.opp_opp] at this
      exact (perp_ne hp).1 this
    · obtain ⟨S', r, v1, -, v3⟩ := turnFloor (z := z) hS hi hiz hd he hp ht ht' hl hl' g1 g2
      exact ⟨S', r, v1, v3⟩
  obtain ⟨T1, r1, v1, o1⟩ := key hT z ⟨hz, by omega⟩ (Or.inl rfl) (h1 _ (Or.inl rfl)) (h2 _ (Or.inl rfl))
  have hne : z + 1 ≠ z := by omega
  obtain ⟨T2, r2, v2, o2⟩ := key r1.valid (z + 1) ⟨by omega, hn⟩ (Or.inr rfl)
    (by rw [o1 _ _ hne]; exact h1 _ (Or.inr rfl)) (by rw [o1 _ _ hne]; exact h2 _ (Or.inr rfl))
  obtain ⟨T3, r3, -⟩ := unstack r2.valid hz hn hd ht ht' (Or.inl hl)
    (by rw [o2 _ _ hne.symm]; exact v1) v2
  refine ⟨T3, ((r1.trans r2).trans r3).congr fun s => ?_⟩
  rw [r2.vert, r1.vert]

lemma Fr.shrink (hT : Valid a b n T) {T' : Cell → Dir} (hT' : Valid a b n T') (hz : 0 ≤ z)
    (hn : z + 1 < n) {l : List Site} {w : Site} (h : Fr z (w :: l) T T')
    (hw : ∀ i, i = z ∨ i = z + 1 → w + (T (cell w i)).sh ∈ l) : Fr z l T T' := by
  refine ⟨h.1, fun s i h1 h2 => ?_⟩
  by_cases hi : i = z ∨ i = z + 1
  swap
  · exact h.1 s i (fun h => hi (Or.inl h)) (fun h => hi (Or.inr h))
  by_cases hs : InR a b s
  swap
  · have : ¬ InB a b n (cell s i) := fun h => hs (inB_cell.1 h).1
    rw [hT.out _ this, hT'.out _ this]
  have hsw : s ≠ w := by rintro rfl; exact h2 (hw i hi)
  refine h.2 s i (by simp [hsw, h1]) ?_
  rw [List.mem_cons, not_or]
  refine ⟨fun h3 => ?_, h2⟩
  by_cases hh : (T (cell s i)).hor = true
  · have hi' : 0 ≤ i ∧ i < n := by omega
    have := (partner hT hi' hs hh).2
    have h4 := hw i hi
    rw [← h3, this, sh_opp, add_neg_cancel_right] at h4
    exact h1 h4
  · apply hsw
    rw [← h3]
    revert hh; cases T (cell s i) <;> simp [Dir.hor, Dir.sh, Dir.vec]

/-- `step` when the two dominoes of the target form a stack -/
lemma stepStack (hT : Valid a b n T) (hz : 0 ≤ z) (hn : z + 1 < n) {l : List Site} {t : Site}
    {d e : Dir} (hd : d.hor = true) (he : e.hor = true) (hp : d.perp e = true)
    (ht : InR a b t) (ht' : InR a b (t + e.sh + d.sh)) (hl : t ∈ l) (hl' : t + e.sh + d.sh ∈ l)
    (hv : Vert T z t) (h1 : T (cell (t + e.sh + d.sh) z) = d.opp)
    (h2 : T (cell (t + e.sh + d.sh) (z + 1)) = d.opp) :
    ∃ T', Res a b n z l T T' (fun s => (Vert T z s ∧ s ≠ t) ∨ s = t + e.sh + d.sh) := by
  have p1 := partner hT ⟨hz, by omega⟩ ht' (by rw [h1]; exact hor_opp hd)
  have p2 := (partner hT ⟨by omega, hn⟩ ht' (by rw [h2]; exact hor_opp hd)).2
  rw [h1, sh_opp, add_neg_cancel_right, Dir.opp_opp] at p1
  rw [h2, sh_opp, add_neg_cancel_right, Dir.opp_opp] at p2
  have hte : t ≠ t + e.sh := fun h => sh_ne he (left_eq_add.1 h)
  have htd : t + e.sh ≠ t + e.sh + d.sh := fun h => sh_ne hd (left_eq_add.1 h)
  have htt : t ≠ t + e.sh + d.sh := by
    intro h
    rw [add_assoc] at h
    have := left_eq_add.1 h
    revert this hp hd he
    cases d <;> cases e <;> decide
  obtain ⟨T1, r1, o1⟩ := unstack (l := (t + e.sh) :: l) hT hz hn hd p1.1 ht'
    (Or.inl List.mem_cons_self) p1.2 p2
  obtain ⟨T2, r2, -⟩ := meet r1.valid hz hn he ht p1.1 (List.mem_cons_of_mem _ hl)
    List.mem_cons_self ((r1.vert _).2 (Or.inl hv)) ((r1.vert _).2 (Or.inr (Or.inl rfl)))
  have r := r1.trans r2
  refine ⟨T2, r.valid, r.reach, Fr.shrink hT r.valid hz hn r.fr ?_, fun s => ?_⟩
  · rintro i (rfl | rfl)
    · rw [p1.2]; exact hl'
    · rw [p2]; exact hl'
  · rw [r2.vert, r1.vert]
    constructor
    · rintro ⟨h | h | h, h3, h4⟩
      exacts [Or.inl ⟨h, h3⟩, absurd h h4, Or.inr h]
    · rintro (⟨h, h3⟩ | rfl)
      · refine ⟨Or.inl h, h3, ?_⟩
        rintro rfl
        rw [Vert, p1.2] at h
        exact (hor_ne hd).1 h
      · exact ⟨Or.inr (Or.inr rfl), htt.symm, htd.symm⟩

/-- `step` when the two dominoes of the target point to different sites: one trit -/
lemma stepTrit (hT : Valid a b n T) (hz : 0 ≤ z) (hn : z + 1 < n) {l : List Site} {t : Site}
    {d e : Dir} (hd : d.hor = true) (he : e.hor = true) (hp : d.perp e = true)
    (ht : InR a b t) (ht' : InR a b (t + d.sh + e.sh)) (hl : t ∈ l) (hl' : t + d.sh + e.sh ∈ l)
    (hv : Vert T z t) (h1 : T (cell (t + d.sh + e.sh) z) = d.opp)
    (h2 : T (cell (t + d.sh + e.sh) (z + 1)) = e.opp) :
    ∃ T', Res a b n z l T T' (fun s => (Vert T z s ∧ s ≠ t) ∨ s = t + d.sh + e.sh) := by
  have p1 := partner hT ⟨hz, by omega⟩ ht' (by rw [h1]; exact hor_opp hd)
  have p2 := partner hT ⟨by omega, hn⟩ ht' (by rw [h2]; exact hor_opp he)
  have q1 : t + d.sh + e.sh + -d.sh = t + e.sh := by abel
  rw [h1, sh_opp, q1, Dir.opp_opp] at p1
  rw [h2, sh_opp, add_neg_cancel_right, Dir.opp_opp] at p2
  have c1 : cell (t + d.sh) z + d.opp.vec = cell t z := by
    rw [cell_add (hor_opp hd), sh_opp, add_neg_cancel_right]
  have c2 := cell_U (t + d.sh) z
  have c3 : cell (t + d.sh) z + e.vec = cell (t + d.sh + e.sh) z := cell_add he
  have c4 := cell_U t z
  have c5 : cell (t + d.sh) (z + 1) + e.vec = cell (t + d.sh + e.sh) (z + 1) := cell_add he
  have c6 : cell (t + d.sh + e.sh) z + d.opp.vec = cell (t + e.sh) z := by
    rw [cell_add (hor_opp hd), sh_opp, q1]
  have hp1 : d.opp.perp .U = true := (hor_perp_U (hor_opp hd)).2
  have hp2 : Dir.U.perp e = true := (hor_perp_U he).1
  have hp3 : e.perp d.opp = true := perp_symm (perp_opp hp)
  obtain ⟨hV, hR⟩ := trit_move (c := cell (t + d.sh) z) hT hp1 hp2 hp3
    (by rw [c1]; exact inB_cell.2 ⟨ht, hz, by omega⟩)
    (by rw [c2]; exact inB_cell.2 ⟨p2.1, by omega, hn⟩)
    (by rw [c3]; exact inB_cell.2 ⟨ht', hz, by omega⟩)
    (by rw [c1]; exact hv) (by rw [c2]; exact p2.2) (by rw [c3]; exact h1)
  obtain ⟨v1, v2, v3, v4, v5, v6, v7⟩ := trit_vals T (cell (t + d.sh) z) hp1 hp2 hp3
  rw [c1] at v1; rw [c2] at v2; rw [c3] at v3; rw [c1, c4] at v4; rw [c2, c5] at v5
  rw [c3, c6] at v6
  rw [c1, c2, c3, c4, c5, c6] at v7
  have hne : z + 1 ≠ z := by omega
  have v7' : ∀ s i, ¬ ((s = t ∨ s = t + d.sh + e.sh) ∧ (i = z ∨ i = z + 1)) →
      ¬ (s = t + d.sh ∧ i = z + 1) → ¬ (s = t + e.sh ∧ i = z) →
      tritFn T (cell (t + d.sh) z) d.opp .U e (cell s i) = T (cell s i) := by
    intro s i g1 g2 g3
    apply v7 <;> intro h0 <;> rw [cell_inj] at h0
    · exact g1 ⟨Or.inl h0.1, Or.inl h0.2⟩
    · exact g2 h0
    · exact g1 ⟨Or.inr h0.1, Or.inl h0.2⟩
    · exact g1 ⟨Or.inl h0.1, Or.inr h0.2⟩
    · exact g1 ⟨Or.inr h0.1, Or.inr h0.2⟩
    · exact g3 h0
  refine ⟨_, hV, hR, ⟨fun s i g1 g2 => ?_, fun s i g1 g2 => ?_⟩, fun s => ?_⟩
  · exact v7' s i (fun h => h.2.elim g1 g2) (fun h => g2 h.2) (fun h => g1 h.2)
  · refine v7' s i ?_ ?_ ?_
    · rintro ⟨rfl | rfl, -⟩
      exacts [g1 hl, g1 hl']
    · rintro ⟨rfl, rfl⟩
      rw [p2.2] at g2; exact g2 hl'
    · rintro ⟨rfl, rfl⟩
      rw [p1.2, add_right_comm] at g2; exact g2 hl'
  · by_cases k1 : s = t + d.sh + e.sh
    · subst k1; simp [Vert, v3]
    by_cases k2 : s = t
    · subst k2; simp [Vert, v1, (hor_ne he).1, k1]
    by_cases k3 : s = t + e.sh
    · subst k3; simp [Vert, v6, p1.2, (hor_ne hd).1, (hor_ne (hor_opp he)).1, k1]
    simp only [Vert]
    rw [v7' s z (fun h => h.1.elim k2 k1) (fun h => hne h.2.symm) (fun h => k3 h.1)]
    simp [k1, k2]

/-- A vertical moves to the opposite site of a 2×2×2 block, if both dominoes of that site lie in
the block. -/
lemma step (hT : Valid a b n T) (hz : 0 ≤ z) (hn : z + 1 < n) {l : List Site} {t : Site}
    {d e : Dir} (hd : d.hor = true) (he : e.hor = true) (hp : d.perp e = true)
    (ht : InR a b t) (ht' : InR a b (t + d.sh + e.sh)) (hl : t ∈ l) (hl' : t + d.sh + e.sh ∈ l)
    (hv : Vert T z t)
    (h : ∀ i, i = z ∨ i = z + 1 →
      T (cell (t + d.sh + e.sh) i) = d.opp ∨ T (cell (t + d.sh + e.sh) i) = e.opp) :
    ∃ T', Res a b n z l T T' (fun s => (Vert T z s ∧ s ≠ t) ∨ s = t + d.sh + e.sh) := by
  have c : t + d.sh + e.sh = t + e.sh + d.sh := add_right_comm _ _ _
  rcases h z (Or.inl rfl) with h1 | h1 <;> rcases h (z + 1) (Or.inr rfl) with h2 | h2
  · rw [c] at ht' hl' h1 h2 ⊢; exact stepStack hT hz hn hd he hp ht ht' hl hl' hv h1 h2
  · exact stepTrit hT hz hn hd he hp ht ht' hl hl' hv h1 h2
  · rw [c] at ht' hl' h1 h2 ⊢; exact stepTrit hT hz hn he hd (perp_symm hp) ht ht' hl hl' hv h1 h2
  · exact stepStack hT hz hn he hd (perp_symm hp) ht ht' hl hl' hv h1 h2

end
end DominoBox
