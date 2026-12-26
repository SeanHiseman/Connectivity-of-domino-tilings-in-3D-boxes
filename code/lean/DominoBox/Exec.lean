import DominoBox.Steps

/-!
# Lemma 4: a path without conflicts can be carried out

A path is a list of sites. `Good` says that consecutive sites are linked through a vertex as in the
flow, that no site occurs twice, and that dominoes join two sites of the path only if they are
consecutive, the white one first.
-/

namespace DominoBox

/-- the colour of a site; `true` is black. The offset `κ` allows to exchange the colours. -/
def col (κ : ℤ) (t : Site) : Bool := decide ((t.1 + t.2 + κ) % 2 = 0)

/-- number of dominoes of the site (both floors) that point to one of the two sides at `k` -/
def dg (T : Cell → Dir) (z : ℤ) (t : Site) (k : Corner) : ℕ :=
  deg (T (cell t z)) (T (cell t (z + 1))) k

def Link (T : Cell → Dir) (z κ : ℤ) (t t' : Site) : Prop :=
  ∃ k k' : Corner, t + k.off = t' + k'.off ∧ dg T z t k = (if col κ t then 0 else 2) ∧
    dg T z t' k' = (if col κ t' then 2 else 0)

/-- `s` is the partner of `t` in one of the two floors -/
def Par (T : Cell → Dir) (z : ℤ) (t s : Site) : Prop :=
  ∃ i, (i = z ∨ i = z + 1) ∧ (T (cell t i)).hor = true ∧ t + (T (cell t i)).sh = s

def Good (a b : ℤ) (T : Cell → Dir) (z κ : ℤ) : Site → List Site → Prop
  | t, [] => InR a b t ∧ (col κ t = false → Vert T z t)
  | t, t' :: r => InR a b t ∧ Link T z κ t t' ∧ t ∉ t' :: r ∧ (∀ s ∈ r, ¬ Par T z t s) ∧
      (Par T z t t' → col κ t = false) ∧ Good a b T z κ t' r

lemma deg_two : ∀ (p q : Dir) (k : Corner), deg p q k = 2 →
    (p = k.cw ∨ p = k.ccw) ∧ (q = k.cw ∨ q = k.ccw) := by decide
lemma deg_vert : ∀ k : Corner, deg .U .D k = 0 := by decide
lemma corner_dirs : ∀ k : Corner, k.cw.hor = true ∧ k.ccw.hor = true ∧ k.cw.perp k.ccw = true ∧
    k.ccw.perp k.cw = true := by decide

lemma diag {κ : ℤ} {t t' : Site} {k k' : Corner} (h : t + k.off = t' + k'.off)
    (hc : col κ t = col κ t') (hne : t ≠ t') :
    t' = t + k.cw.sh + k.ccw.sh ∧ k'.cw = k.cw.opp ∧ k'.ccw = k.ccw.opp := by
  obtain ⟨x, y⟩ := t
  obtain ⟨x', y'⟩ := t'
  simp only [col, decide_eq_decide] at hc
  cases k <;> cases k' <;>
    simp [Corner.off, Corner.cw, Corner.ccw, Dir.sh, Dir.vec, Dir.opp, Prod.ext_iff] at h hne ⊢ <;>
    omega

lemma side {κ : ℤ} {t t' : Site} {k k' : Corner} (h : t + k.off = t' + k'.off)
    (hc : col κ t ≠ col κ t') :
    (t' = t + k.ccw.sh ∧ k'.cw = k.ccw.opp ∧ k'.ccw = k.cw) ∨
    (t' = t + k.cw.sh ∧ k'.ccw = k.cw.opp ∧ k'.cw = k.ccw) := by
  obtain ⟨x, y⟩ := t
  obtain ⟨x', y'⟩ := t'
  simp only [col, ne_eq, decide_eq_decide] at hc
  cases k <;> cases k' <;>
    simp [Corner.off, Corner.cw, Corner.ccw, Dir.sh, Dir.vec, Dir.opp, Prod.ext_iff] at h ⊢ <;>
    omega

lemma col_sh (κ : ℤ) (t : Site) {d : Dir} (h : d.hor = true) : col κ (t + d.sh) = !col κ t := by
  obtain ⟨x, y⟩ := t
  revert h
  cases d <;> simp [Dir.hor, col, Dir.sh, Dir.vec, ← decide_not, decide_eq_decide] <;> omega

section
variable {a b n : ℕ} {T : Cell → Dir} {z κ : ℤ}

lemma Par.symm (hT : Valid a b n T) (hz : 0 ≤ z) (hn : z + 1 < n) {t s : Site} (ht : InR a b t)
    (h : Par T z t s) : Par T z s t := by
  obtain ⟨i, hi, hh, rfl⟩ := h
  have hi' : 0 ≤ i ∧ i < n := by omega
  have := (partner hT hi' ht hh).2
  exact ⟨i, hi, by rw [this]; exact hor_opp hh, by rw [this, sh_opp, add_neg_cancel_right]⟩

lemma Par.col (κ : ℤ) {t s : Site} (h : Par T z t s) : col κ s = !DominoBox.col κ t := by
  obtain ⟨i, -, hh, rfl⟩ := h; exact col_sh κ t hh

lemma dg_vert (hT : Valid a b n T) (hz : 0 ≤ z) (hn : z + 1 < n) {t : Site} (ht : InR a b t)
    (h : Vert T z t) (k : Corner) : dg T z t k = 0 := by
  rw [dg, (vert_up hT hz hn ht).1 h, h]; exact deg_vert k

lemma not_vert_of_dg (hT : Valid a b n T) (hz : 0 ≤ z) (hn : z + 1 < n) {t : Site} (ht : InR a b t)
    {k : Corner} (h : dg T z t k = 2) : ¬ Vert T z t := fun h' => by
  rw [dg_vert hT hz hn ht h' k] at h; omega

/-- the frame: a site outside `l` without partner in `l` keeps its dominoes -/
lemma Fr.same {l : List Site} {T' : Cell → Dir} (h : Fr z l T T') {s : Site} (hs : s ∉ l)
    (hp : ∀ s' ∈ l, ¬ Par T z s s') {i : ℤ} (hi : i = z ∨ i = z + 1) :
    T' (cell s i) = T (cell s i) := by
  refine h.2 s i hs fun h' => ?_
  by_cases hh : (T (cell s i)).hor = true
  · exact hp _ h' ⟨i, hi, hh, rfl⟩
  · apply hs
    have : (T (cell s i)).sh = 0 := by revert hh; cases T (cell s i) <;> simp [Dir.hor, Dir.sh, Dir.vec]
    rwa [this, add_zero] at h'

lemma Good.inR {t : Site} {l : List Site} (h : Good a b T z κ t l) : InR a b t := by
  cases l <;> exact h.1

lemma Good.all : ∀ {l : List Site} {t : Site}, Good a b T z κ t l → ∀ s ∈ t :: l, InR a b s
  | [], t, h, s, hs => by rw [List.mem_singleton.1 hs]; exact h.1
  | t' :: r, t, h, s, hs => by
      rcases List.mem_cons.1 hs with rfl | hs
      · exact h.1
      · exact Good.all h.2.2.2.2.2 s hs

lemma Good.congr {T' : Cell → Dir} : ∀ {l : List Site} {t : Site}, Good a b T z κ t l →
    (∀ s ∈ t :: l, ∀ i, i = z ∨ i = z + 1 → T' (cell s i) = T (cell s i)) →
    Good a b T' z κ t l
  | [], t, h, e => ⟨h.1, fun hc => by
      rw [Vert, e t (by simp) z (Or.inl rfl)]; exact h.2 hc⟩
  | t' :: r, t, h, e => by
      obtain ⟨h1, ⟨k, k', g1, g2, g3⟩, h3, h4, h5, h6⟩ := h
      have par : ∀ s, Par T' z t s → Par T z t s := by
        rintro s ⟨i, hi, hh⟩
        rw [e t (by simp) i hi] at hh
        exact ⟨i, hi, hh⟩
      refine ⟨h1, ⟨k, k', g1, ?_, ?_⟩, h3, fun s hs h => h4 s hs (par s h), fun h => h5 (par _ h),
        Good.congr h6 fun s hs => e s (List.mem_cons_of_mem _ hs)⟩
      · rw [dg, e t (by simp) z (Or.inl rfl), e t (by simp) _ (Or.inr rfl)]; exact g2
      · rw [dg, e t' (by simp) z (Or.inl rfl), e t' (by simp) _ (Or.inr rfl)]; exact g3

/-- after a move that puts a vertical on the black site `t'`, the rest of the path is still good -/
lemma Good.after (hT : Valid a b n T) (hz : 0 ≤ z) (hn : z + 1 < n) {T' : Cell → Dir}
    (hT' : Valid a b n T') {t t' : Site} {r : List Site} (ht : InR a b t)
    (hne : t ∉ r) (hp : ∀ s ∈ r, ¬ Par T z t s) (h : Good a b T z κ t' r)
    (hc : col κ t' = true) (hf : Fr z [t, t'] T T') (hv : Vert T' z t') :
    Good a b T' z κ t' r := by
  cases r with
  | nil => exact ⟨h.1, fun h' => by simp [hc] at h'⟩
  | cons t'' r' =>
    obtain ⟨h1, ⟨k, k', g1, g2, g3⟩, h3, h4, h5, h6⟩ := h
    have hin : ∀ s ∈ t'' :: r', ∀ i, i = z ∨ i = z + 1 → T' (cell s i) = T (cell s i) := by
      intro s hs i hi
      refine hf.same ?_ ?_ hi
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨fun h => hne (h ▸ hs), fun h => h3 (h ▸ hs)⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        have hsR : InR a b s := h6.all s hs
        have key : ∀ u, ¬ Par T z u s → ¬ Par T z s u := fun u hnu hsu =>
          hnu (hsu.symm hT hz hn hsR)
        refine ⟨key t (hp s hs), key t' fun h => ?_⟩
        rcases List.mem_cons.1 hs with rfl | hs'
        · have := h5 h; simp [hc] at this
        · exact h4 s hs' h
    have hnp : ∀ s, ¬ Par T' z t' s := by
      rintro s ⟨i, hi, hh, -⟩
      rcases hi with rfl | rfl
      · rw [hv] at hh; simp [Dir.hor] at hh
      · rw [(vert_up hT' hz hn h1).1 hv] at hh; simp [Dir.hor] at hh
    refine ⟨h1, ⟨k, k', g1, ?_, ?_⟩, h3, fun s _ => hnp s, fun h => absurd h (hnp _),
      h6.congr hin⟩
    · rw [dg_vert hT' hz hn h1 hv, hc]; rfl
    · rw [dg, hin t'' (by simp) z (Or.inl rfl), hin t'' (by simp) _ (Or.inr rfl)]; exact g3

/-- the verticals after the path `t :: l` has been carried out -/
def After (T : Cell → Dir) (z κ : ℤ) (t : Site) (l : List Site) (s : Site) : Prop :=
  if h : l = [] then Vert T z s
  else if s = t then col κ t = false
  else if s = l.getLast h then col κ s = true
  else Vert T z s

lemma After.off {t s : Site} {l : List Site} (h : s ∉ t :: l) :
    After T z κ t l s ↔ Vert T z s := by
  rw [List.mem_cons, not_or] at h
  unfold After
  split
  · rfl
  · rename_i h1
    rw [if_neg h.1, if_neg (fun e => h.2 (by rw [e]; exact List.getLast_mem h1))]

/-- the first site of a path that does not start with a black vertical gets a vertical -/
lemma After.head {t : Site} {l : List Site} (h : Good a b T z κ t l) (hc : col κ t = false) :
    After T z κ t l t := by
  unfold After
  split
  · rename_i h1; subst h1; exact h.2 hc
  · rw [if_pos rfl]; exact hc

/-- a covered first site of the rest path behaves the same in `After` for the longer path -/
lemma After.cons {t t' s : Site} {r : List Site} (hs : s ≠ t) (hs' : s ≠ t') :
    After T z κ t (t' :: r) s ↔ After T z κ t' r s := by
  unfold After
  rw [dif_neg (List.cons_ne_nil _ _), if_neg hs]
  cases r with
  | nil => simp [hs']
  | cons u r => simp [hs']

lemma After.snd {t t' : Site} {r : List Site} (hne : t' ≠ t) (hr : t' ∉ r) :
    After T z κ t (t' :: r) t' ↔ if r = [] then col κ t' = true else Vert T z t' := by
  unfold After
  rw [dif_neg (List.cons_ne_nil _ _), if_neg hne]
  cases r with
  | nil => simp
  | cons u r =>
    have : t' ≠ (t' :: u :: r).getLast (List.cons_ne_nil _ _) := by
      intro e
      rw [List.getLast_cons (List.cons_ne_nil _ _)] at e
      exact hr (by rw [e]; exact List.getLast_mem _)
    rw [if_neg this]; simp

lemma After.fst {t t' : Site} {r : List Site} :
    After T z κ t (t' :: r) t ↔ col κ t = false := by
  unfold After; simp

lemma Good.snd_notMem {t : Site} {l : List Site} (h : Good a b T z κ t l) : t ∉ l := by
  cases l with
  | nil => simp
  | cons t' r => exact h.2.2.1

/-- a white site with a successor is not vertical -/
lemma Good.white (hT : Valid a b n T) (hz : 0 ≤ z) (hn : z + 1 < n) {t : Site} {l : List Site}
    (h : Good a b T z κ t l) (hl : l ≠ []) (hc : col κ t = false) : ¬ Vert T z t := by
  cases l with
  | nil => exact absurd rfl hl
  | cons t' r =>
    obtain ⟨h1, ⟨k, k', g1, g2, g3⟩, -⟩ := h
    rw [hc] at g2
    exact not_vert_of_dg hT hz hn h1 g2

theorem exec (hz : 0 ≤ z) (hn : z + 1 < n) : ∀ (l : List Site) (t : Site) (T : Cell → Dir),
    Valid a b n T → Good a b T z κ t l → (col κ t = true → Vert T z t) →
    ∃ T', Res a b n z (t :: l) T T' (After T z κ t l)
  | [], t, T, hT, _, _ => ⟨T, (Res.refl hT _).congr fun s => by simp [After]⟩
  | t' :: r, t, T, hT, h, hv => by
    obtain ⟨h1, ⟨k, k', g1, g2, g3⟩, h3, h4, h5, h6⟩ := id h
    have hne : t ≠ t' := fun e => h3 (e ▸ List.mem_cons_self)
    have hr : t ∉ r := fun e => h3 (List.mem_cons_of_mem _ e)
    have hr' : t' ∉ r := h6.snd_notMem
    have h1' : InR a b t' := h6.inR
    obtain ⟨d1, d2, d3, d4⟩ := corner_dirs k
    obtain ⟨d1', d2', d3', d4'⟩ := corner_dirs k'
    have m1 : t ∈ [t, t'] := by simp
    have m2 : t' ∈ [t, t'] := by simp
    have sub : ∀ s ∈ [t, t'], s ∈ t :: t' :: r := by
      intro s hs; simp at hs; rcases hs with rfl | rfl <;> simp
    -- both floors of a site with two dominoes at a corner
    have two : ∀ {s : Site} {c : Corner}, dg T z s c = 2 → ∀ i, i = z ∨ i = z + 1 →
        T (cell s i) = c.cw ∨ T (cell s i) = c.ccw := by
      rintro s c hs i (rfl | rfl)
      exacts [(deg_two _ _ _ hs).1, (deg_two _ _ _ hs).2]
    cases hc : col κ t <;> cases hc' : col κ t'
    · -- white, white: first the rest, then the vertical moves back from `t'` to `t`
      rw [hc] at g2
      obtain ⟨T1, r1⟩ := exec hz hn r t' T hT h6 (fun h => by simp [hc'] at h)
      have np : ∀ s ∈ t' :: r, ¬ Par T z t s := by
        intro s hs hp
        rcases List.mem_cons.1 hs with rfl | hs
        · have := hp.col κ; simp [hc, hc'] at this
        · exact h4 s hs hp
      have same := fun i (hi : i = z ∨ i = z + 1) => r1.fr.same h3 np hi
      obtain ⟨e1, e2, e3⟩ := diag g1.symm (hc'.trans hc.symm) hne.symm
      obtain ⟨T2, r2⟩ := step (l := [t, t']) r1.valid hz hn d1' d2' d3' h1' (by rw [← e1]; exact h1)
        m2 (by rw [← e1]; exact m1) ((r1.vert t').2 (After.head h6 hc')) (by
          intro i hi
          rw [← e1, same i hi, ← e2, ← e3]
          exact two g2 i hi)
      rw [← e1] at r2
      refine ⟨T2, r2.valid, r1.reach.trans r2.reach,
        (r1.fr.mono fun s hs => List.mem_cons_of_mem _ hs).trans (r2.fr.mono sub), fun s => ?_⟩
      rw [r2.vert, r1.vert]
      by_cases s1 : s = t
      · subst s1; simp [After.fst, hc]
      by_cases s2 : s = t'
      · subst s2
        rw [After.snd s1 hr']
        split
        · simp [hc', s1]
        · rename_i h0; simp [s1, h6.white hT hz hn h0 hc']
      · rw [After.cons s1 s2]; simp [s1, s2]
    · -- white, black: a birth, then the rest
      rw [hc] at g2; rw [hc'] at g3
      have hcc : col κ t ≠ col κ t' := by simp [hc, hc']
      have hB : ∃ T1, Res a b n z [t, t'] T T1 (fun s => Vert T z s ∨ s = t ∨ s = t') := by
        rcases side g1 hcc with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
        · have := birth (l := [t, t']) hT hz hn d2 d1 d3 h1 (by rw [← e1]; exact h1') m1
            (by rw [← e1]; exact m2) (fun i hi => (two g2 i hi).symm)
            (fun i hi => by rw [← e1, ← e2, ← e3]; exact two g3 i hi)
          rwa [← e1] at this
        · have := birth (l := [t, t']) hT hz hn d1 d2 d4 h1 (by rw [← e1]; exact h1') m1
            (by rw [← e1]; exact m2) (fun i hi => two g2 i hi)
            (fun i hi => by rw [← e1, ← e2, ← e3]; exact (two g3 i hi).symm)
          rwa [← e1] at this
      obtain ⟨T1, r1⟩ := hB
      have v1 : Vert T1 z t' := (r1.vert t').2 (Or.inr (Or.inr rfl))
      obtain ⟨T2, r2⟩ := exec hz hn r t' T1 r1.valid
        (h6.after hT hz hn r1.valid h1 hr h4 hc' r1.fr v1) (fun _ => v1)
      refine ⟨T2, r2.valid, r1.reach.trans r2.reach,
        (r1.fr.mono sub).trans (r2.fr.mono fun s hs => List.mem_cons_of_mem _ hs), fun s => ?_⟩
      rw [r2.vert]
      by_cases s1 : s = t
      · subst s1; rw [After.off h3, r1.vert, After.fst]; simp [hc]
      by_cases s2 : s = t'
      · subst s2
        rw [After.snd s1 hr']
        split
        · rename_i h0; subst h0; simp [After, hc', v1]
        · rename_i h0; simp [After, h0, hc', not_vert_of_dg hT hz hn h1' g3]
      · rw [After.cons s1 s2]
        unfold After
        split
        · rw [r1.vert]; simp [s1, s2]
        · rw [r1.vert]; simp [s1, s2]
    · -- black, white: first the rest, then two verticals meet
      obtain ⟨T1, r1⟩ := exec hz hn r t' T hT h6 (fun h => by simp [hc'] at h)
      have v1 : Vert T1 z t := (r1.vert t).2 ((After.off h3).2 (hv hc))
      have v2 : Vert T1 z t' := (r1.vert t').2 (After.head h6 hc')
      have hcc : col κ t ≠ col κ t' := by simp [hc, hc']
      have hB : ∃ T2, Res a b n z [t, t'] T1 T2 (fun s => Vert T1 z s ∧ s ≠ t ∧ s ≠ t') := by
        rcases side g1 hcc with ⟨e1, -, -⟩ | ⟨e1, -, -⟩
        · obtain ⟨T2, r2, -⟩ := meet (l := [t, t']) r1.valid hz hn d2 h1 (by rw [← e1]; exact h1')
            m1 (by rw [← e1]; exact m2) v1 (by rw [← e1]; exact v2)
          rw [← e1] at r2; exact ⟨T2, r2⟩
        · obtain ⟨T2, r2, -⟩ := meet (l := [t, t']) r1.valid hz hn d1 h1 (by rw [← e1]; exact h1')
            m1 (by rw [← e1]; exact m2) v1 (by rw [← e1]; exact v2)
          rw [← e1] at r2; exact ⟨T2, r2⟩
      obtain ⟨T2, r2⟩ := hB
      refine ⟨T2, r2.valid, r1.reach.trans r2.reach,
        (r1.fr.mono fun s hs => List.mem_cons_of_mem _ hs).trans (r2.fr.mono sub), fun s => ?_⟩
      rw [r2.vert, r1.vert]
      by_cases s1 : s = t
      · subst s1; simp [After.fst, hc]
      by_cases s2 : s = t'
      · subst s2
        rw [After.snd s1 hr']
        split
        · simp [hc']
        · rename_i h0; simp [h6.white hT hz hn h0 hc']
      · rw [After.cons s1 s2]; simp [s1, s2]
    · -- black, black: a step, then the rest
      rw [hc'] at g3
      obtain ⟨e1, e2, e3⟩ := diag g1 (hc.trans hc'.symm) hne
      obtain ⟨T1, r1⟩ := step (l := [t, t']) hT hz hn d1 d2 d3 h1 (by rw [← e1]; exact h1')
        m1 (by rw [← e1]; exact m2) (hv hc) (by
          intro i hi
          rw [← e1, ← e2, ← e3]
          exact two g3 i hi)
      rw [← e1] at r1
      have v1 : Vert T1 z t' := (r1.vert t').2 (Or.inr rfl)
      obtain ⟨T2, r2⟩ := exec hz hn r t' T1 r1.valid
        (h6.after hT hz hn r1.valid h1 hr h4 hc' r1.fr v1) (fun _ => v1)
      refine ⟨T2, r2.valid, r1.reach.trans r2.reach,
        (r1.fr.mono sub).trans (r2.fr.mono fun s hs => List.mem_cons_of_mem _ hs), fun s => ?_⟩
      rw [r2.vert]
      by_cases s1 : s = t
      · subst s1; rw [After.off h3, r1.vert, After.fst]; simp [hc, hne]
      by_cases s2 : s = t'
      · subst s2
        rw [After.snd s1 hr']
        split
        · rename_i h0; subst h0; simp [After, hc', v1]
        · rename_i h0; simp [After, h0, hc', not_vert_of_dg hT hz hn h1' g3]
      · rw [After.cons s1 s2]
        unfold After
        split
        · rw [r1.vert]; simp [s1, s2]
        · rw [r1.vert]; simp [s1, s2]

end
end DominoBox
