import DominoBox.Flux

/-!
# Lemma 3: paths without conflicts

The nodes are pairs (vertex, sign). A shortest path in the flow of one sign has no conflict, because
the signs of lines at the two ends of a side that is crossed by a domino are different.
-/

namespace DominoBox

abbrev Node := Site × Bool

def Cov (T : Cell → Dir) (z : ℤ) (t : Site) : Prop :=
  (T (cell t z)).hor = true ∧ (T (cell t (z + 1))).hor = true

/-- the flow enters the site `t` at the node `m` -/
def Ent (T : Cell → Dir) (z κ : ℤ) (t : Site) (m : Node) : Prop :=
  ∃ k : Corner, m.1 = t + k.off ∧ vl T z κ t k m.2 = -1
/-- the flow leaves the site `t` at the node `m` -/
def Lea (T : Cell → Dir) (z κ : ℤ) (t : Site) (m : Node) : Prop :=
  ∃ k : Corner, m.1 = t + k.off ∧ vl T z κ t k m.2 = 1

def Arc (a b : ℤ) (T : Cell → Dir) (z κ : ℤ) (m m' : Node) : Prop :=
  m'.2 = m.2 ∧ ∃ t, InR a b t ∧ Cov T z t ∧ Ent T z κ t m ∧ Lea T z κ t m'

lemma exists_nodup_chain {α : Type*} {r : α → α → Prop} {x y : α}
    (h : Relation.ReflTransGen r x y) :
    ∃ l, List.IsChain r (x :: l) ∧ (x :: l).getLast (List.cons_ne_nil _ _) = y ∧
      (x :: l).Nodup := by
  classical
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], by simp, rfl, by simp⟩
  | @head x x' hx _ ih =>
    obtain ⟨l, h1, h2, h3⟩ := ih
    by_cases hm : x ∈ x' :: l
    · obtain ⟨l1, l2, e⟩ := List.append_of_mem hm
      refine ⟨l2, ?_, ?_, ?_⟩
      · rw [e] at h1; exact h1.right_of_append
      · simp only [e] at h2; rw [← h2, List.getLast_append_of_ne_nil]
      · rw [e] at h3; exact h3.of_append_right
    · exact ⟨x' :: l, List.isChain_cons_cons.2 ⟨hx, h1⟩,
        by rw [List.getLast_cons (List.cons_ne_nil _ _)]; exact h2,
        List.nodup_cons.2 ⟨hm, h3⟩⟩

lemma sign_white : ∀ (p q : Dir) (k : Corner) (s : Bool), val false p q k s = 1 →
    (1 ≤ nn p q .E → (k = .NE ∧ s = !(nn p q .E).bodd) ∨ (k = .SE ∧ s = (nn p q .E).bodd)) ∧
    (1 ≤ nn p q .W → (k = .NW ∧ s = (nn p q .W).bodd) ∨ (k = .SW ∧ s = !(nn p q .W).bodd)) ∧
    (1 ≤ nn p q .N → (k = .NE ∧ s = !(nn p q .N).bodd) ∨ (k = .NW ∧ s = (nn p q .N).bodd)) ∧
    (1 ≤ nn p q .S → (k = .SE ∧ s = (nn p q .S).bodd) ∨ (k = .SW ∧ s = !(nn p q .S).bodd)) := by
  decide

lemma val_uniq : ∀ (b : Bool) (p q : Dir) (k k' : Corner) (s : Bool), p.hor = true → q.hor = true →
    val b p q k s = -1 → val b p q k' s = -1 → k = k' := by decide

section
variable {a b n : ℕ} {T : Cell → Dir} {z κ : ℤ}

lemma nn_symm (hT : Valid a b n T) (hz : 0 ≤ z) (hn : z + 1 < n) {t : Site} {d : Dir}
    (hd : d.hor = true) (ht : InR a b t) (ht' : InR a b (t + d.sh)) :
    nn (T (cell t z)) (T (cell t (z + 1))) d =
      nn (T (cell (t + d.sh) z)) (T (cell (t + d.sh) (z + 1))) d.opp := by
  have key : ∀ i : ℤ, 0 ≤ i ∧ i < n → (T (cell t i) = d ↔ T (cell (t + d.sh) i) = d.opp) := by
    intro i hi
    constructor
    · intro h
      have := (partner hT hi ht (by rw [h]; exact hd)).2
      rwa [h] at this
    · intro h
      have := (partner hT hi ht' (by rw [h]; exact hor_opp hd)).2
      rwa [h, sh_opp, add_neg_cancel_right, Dir.opp_opp] at this
  unfold nn
  simp only [key z ⟨hz, by omega⟩, key (z + 1) ⟨by omega, hn⟩]

/-- The key fact: if a domino joins a white site `w` and a black site `u`, and a line of sign `s`
leaves `w` and a line of the same sign enters `u`, then both use the same vertex. -/
lemma same_vertex (hT : Valid a b n T) (hz : 0 ≤ z) (hn : z + 1 < n) {w u : Site}
    (hw : InR a b w) (hu : InR a b u) (hc : col κ w = false) (hp : Par T z w u) {m m' : Node}
    (hm : Lea T z κ w m) (hm' : Ent T z κ u m') (hs : m.2 = m'.2) : m = m' := by
  have hc' : col κ u = true := by rw [hp.col κ, hc]; rfl
  obtain ⟨i, hi, hh, rfl⟩ := hp
  obtain ⟨k, e, hk⟩ := hm
  obtain ⟨k', e', hk'⟩ := hm'
  have h1 : 1 ≤ nn (T (cell w z)) (T (cell w (z + 1))) (T (cell w i)) := by
    unfold nn; rcases hi with rfl | rfl <;> simp
  have h2 := nn_symm hT hz hn hh hw hu
  rw [vl, hc] at hk; rw [vl, hc'] at hk'
  have sw := sign_white _ _ _ _ hk
  have sb := sign_black _ _ _ _ hk'
  refine Prod.ext ?_ hs
  rw [e, e']
  rw [← hs] at sb
  generalize T (cell w i) = d at *
  have sb' := h2 ▸ h1
  cases d <;> simp only [Dir.hor] at hh <;> try (exact absurd hh (by decide))
  · have A := sw.1 h1; have B := sb.2.1 sb'
    simp only [Dir.opp] at h2
    rw [← h2] at B
    rcases A with ⟨rfl, A⟩ | ⟨rfl, A⟩ <;> rcases B with ⟨rfl, B⟩ | ⟨rfl, B⟩ <;>
      first
      | (simp [Corner.off, Dir.sh, Dir.vec, Prod.ext_iff]; done)
      | (rw [A] at B; simp at B)
  · have A := sw.2.1 h1; have B := sb.1 sb'
    simp only [Dir.opp] at h2
    rw [← h2] at B
    rcases A with ⟨rfl, A⟩ | ⟨rfl, A⟩ <;> rcases B with ⟨rfl, B⟩ | ⟨rfl, B⟩ <;>
      first
      | (simp [Corner.off, Dir.sh, Dir.vec, Prod.ext_iff]; done)
      | (rw [A] at B; simp at B)
  · have A := sw.2.2.1 h1; have B := sb.2.2.2 sb'
    simp only [Dir.opp] at h2
    rw [← h2] at B
    rcases A with ⟨rfl, A⟩ | ⟨rfl, A⟩ <;> rcases B with ⟨rfl, B⟩ | ⟨rfl, B⟩ <;>
      first
      | (simp [Corner.off, Dir.sh, Dir.vec, Prod.ext_iff]; done)
      | (rw [A] at B; simp at B)
  · have A := sw.2.2.2 h1; have B := sb.2.2.1 sb'
    simp only [Dir.opp] at h2
    rw [← h2] at B
    rcases A with ⟨rfl, A⟩ | ⟨rfl, A⟩ <;> rcases B with ⟨rfl, B⟩ | ⟨rfl, B⟩ <;>
      first
      | (simp [Corner.off, Dir.sh, Dir.vec, Prod.ext_iff]; done)
      | (rw [A] at B; simp at B)

lemma ent_uniq {t : Site} (hc : Cov T z t) {m m' : Node} (h : Ent T z κ t m) (h' : Ent T z κ t m')
    (hs : m.2 = m'.2) : m = m' := by
  obtain ⟨k, e, hk⟩ := h
  obtain ⟨k', e', hk'⟩ := h'
  rw [← hs] at hk'
  have := val_uniq _ _ _ k k' _ hc.1 hc.2 hk hk'
  subst this
  exact Prod.ext (e.trans e'.symm) hs

lemma Ent.dg {t : Site} {k : Corner} {s : Bool} (h : vl T z κ t k s = -1) :
    dg T z t k = if col κ t then 2 else 0 := (val_deg _ _ _ _ _).2.1 h
lemma Lea.dg {t : Site} {k : Corner} {s : Bool} (h : vl T z κ t k s = 1) :
    dg T z t k = if col κ t then 0 else 2 := (val_deg _ _ _ _ _).1 h

/-- A path of nodes without repetition gives a good path of sites. -/
lemma build (hT : Valid a b n T) (hz : 0 ≤ z) (hn : z + 1 < n) {y : Site} (hy : InR a b y)
    (hyv : col κ y = false → Vert T z y) : ∀ (l : List Node) (m : Node),
    List.IsChain (Arc a b T z κ) (m :: l) → (m :: l).Nodup →
    Ent T z κ y ((m :: l).getLast (List.cons_ne_nil _ _)) →
    ∃ t r, Good a b T z κ t r ∧ (t :: r).getLast (List.cons_ne_nil _ _) = y ∧ Ent T z κ t m ∧
      (∀ u ∈ r, ∃ m' ∈ l, m'.2 = m.2 ∧ Ent T z κ u m') ∧
      (∀ u ∈ t :: r, col κ u = false → Vert T z u ∨ ∃ m' ∈ l, m'.2 = m.2 ∧ Lea T z κ u m')
  | [], m, _, _, he => ⟨y, [], ⟨hy, hyv⟩, rfl, he, by simp, by
      intro u hu hc; rw [List.mem_singleton.1 hu] at hc ⊢; exact Or.inl (hyv hc)⟩
  | m' :: l, m, hch, hnd, he => by
    obtain ⟨⟨hs, t0, h0, hcov, hE, hL⟩, hch'⟩ := List.isChain_cons_cons.1 hch
    obtain ⟨hm, hnd'⟩ := List.nodup_cons.1 hnd
    rw [List.getLast_cons (List.cons_ne_nil _ _)] at he
    obtain ⟨t, r, hg, hlast, hEt, I1, I3⟩ := build hT hz hn hy hyv l m' hch' hnd' he
    have hm' := (List.nodup_cons.1 hnd').1
    -- entry nodes of all later sites
    have I1' : ∀ u ∈ t :: r, ∃ m'' ∈ m' :: l, m''.2 = m.2 ∧ Ent T z κ u m'' := by
      intro u hu
      rcases List.mem_cons.1 hu with rfl | hu
      · exact ⟨m', by simp, hs, hEt⟩
      · obtain ⟨m'', h1, h2, h3⟩ := I1 u hu
        exact ⟨m'', List.mem_cons_of_mem _ h1, h2.trans hs, h3⟩
    -- a black `t0` is not joined to a later white site
    have black : ∀ u ∈ t :: r, col κ t0 = true → ¬ Par T z t0 u := by
      intro u hu hc hp
      have huR := hg.all u hu
      have hcu : col κ u = false := by rw [hp.col κ, hc]; rfl
      have hp' := hp.symm hT hz hn h0
      rcases I3 u hu hcu with hv | ⟨m'', h1, h2, h3⟩
      · obtain ⟨i, hi, hh, -⟩ := hp'
        rcases hi with rfl | rfl
        · rw [hv] at hh; simp [Dir.hor] at hh
        · rw [(vert_up hT hz hn huR).1 hv] at hh; simp [Dir.hor] at hh
      · have := same_vertex hT hz hn huR h0 hcu hp' h3 hE (h2.trans hs)
        exact hm (this ▸ List.mem_cons_of_mem _ h1)
    refine ⟨t0, t :: r, ⟨h0, ?_, ?_, ?_, ?_, hg⟩, ?_, hE, I1', ?_⟩
    · obtain ⟨k, e, hk⟩ := hL
      obtain ⟨k', e', hk'⟩ := hEt
      exact ⟨k, k', e.symm.trans e', Lea.dg hk, Ent.dg hk'⟩
    · intro hu
      obtain ⟨m'', h1, h2, h3⟩ := I1' t0 hu
      exact hm (ent_uniq hcov hE h3 h2.symm ▸ h1)
    · intro u hu hp
      cases hc : col κ t0
      · obtain ⟨m'', h1, h2, h3⟩ := I1 u hu
        have := same_vertex hT hz hn h0 (hg.all u (List.mem_cons_of_mem _ hu)) hc hp hL h3 h2.symm
        exact hm' (this ▸ h1)
      · exact black u (List.mem_cons_of_mem _ hu) hc hp
    · intro hp
      by_contra hc
      exact black t (by simp) (by simpa using hc) hp
    · rw [List.getLast_cons (List.cons_ne_nil _ _)]; exact hlast
    · intro u hu hc
      rcases List.mem_cons.1 hu with rfl | hu
      · exact Or.inr ⟨m', by simp, hs, hL⟩
      · rcases I3 u hu hc with h | ⟨m'', h1, h2, h3⟩
        · exact Or.inl h
        · exact Or.inr ⟨m'', List.mem_cons_of_mem _ h1, h2.trans hs, h3⟩

/-- the nodes that the flow reaches from the black verticals -/
def Rch (a b : ℤ) (T : Cell → Dir) (z κ : ℤ) (m : Node) : Prop :=
  ∃ x m0, InR a b x ∧ Vert T z x ∧ col κ x = true ∧ Lea T z κ x m0 ∧
    Relation.ReflTransGen (Arc a b T z κ) m0 m

/-- Lemma 3: if the flow of the black verticals enters `y`, a good path leads from a black
vertical to `y`. -/
theorem good_path (hT : Valid a b n T) (hz : 0 ≤ z) (hn : z + 1 < n) {y : Site} (hy : InR a b y)
    (hyv : col κ y = false → Vert T z y) {m : Node} (hr : Rch a b T z κ m) (hE : Ent T z κ y m) :
    ∃ x t r, Good a b T z κ x (t :: r) ∧ Vert T z x ∧ col κ x = true ∧
      (t :: r).getLast (List.cons_ne_nil _ _) = y := by
  obtain ⟨x, m0, hx, hv, hc, hL, hp⟩ := hr
  obtain ⟨l, h1, h2, h3⟩ := exists_nodup_chain hp
  obtain ⟨t, r, hg, hlast, hEt, I1, -⟩ := build hT hz hn hy hyv l m0 h1 h3 (h2 ▸ hE)
  have npar : ∀ s, ¬ Par T z x s := by
    rintro s ⟨i, hi, hh, -⟩
    rcases hi with rfl | rfl
    · rw [hv] at hh; simp [Dir.hor] at hh
    · rw [(vert_up hT hz hn hx).1 hv] at hh; simp [Dir.hor] at hh
  refine ⟨x, t, r, ⟨hx, ?_, ?_, fun s _ => npar s, fun h => absurd h (npar _), hg⟩, hv, hc, hlast⟩
  · obtain ⟨k, e, hk⟩ := hL
    obtain ⟨k', e', hk'⟩ := hEt
    exact ⟨k, k', e.symm.trans e', Lea.dg hk, Ent.dg hk'⟩
  · -- the flow never enters a black vertical
    intro hu
    have : ∃ m', Ent T z κ x m' := by
      rcases List.mem_cons.1 hu with rfl | hu
      · exact ⟨_, hEt⟩
      · obtain ⟨m', -, -, h⟩ := I1 x hu; exact ⟨m', h⟩
    obtain ⟨m', k, -, hk⟩ := this
    have := Ent.dg hk
    rw [hc, dg_vert hT hz hn hx hv] at this
    simp at this

end
end DominoBox
