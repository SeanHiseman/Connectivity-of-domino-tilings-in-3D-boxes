import Mathlib

namespace PhysicsCommons.PC004168

/-- The nearest-neighbor graph of a box with open boundaries. -/
def boxGraph (n₁ n₂ n₃ : ℕ) : SimpleGraph (Fin n₁ × Fin n₂ × Fin n₃) :=
  (SimpleGraph.pathGraph n₁).boxProd
    ((SimpleGraph.pathGraph n₂).boxProd (SimpleGraph.pathGraph n₃))

/-- The perfect matchings of a graph, viewed as spanning matching subgraphs. -/
abbrev PerfectMatching {V : Type*} (G : SimpleGraph V) :=
  {M : G.Subgraph // M.IsPerfectMatching}

/-- Two perfect matchings are adjacent when their symmetric difference is a single
simple cycle of length four or six. -/
def moveGraph (n₁ n₂ n₃ : ℕ) : SimpleGraph (PerfectMatching (boxGraph n₁ n₂ n₃)) where
  Adj M N :=
    ∃ v, ∃ c : (boxGraph n₁ n₂ n₃).Walk v v,
      c.IsCycle ∧ (c.length = 4 ∨ c.length = 6) ∧
        symmDiff M.val.edgeSet N.val.edgeSet = c.edgeSet
  symm.symm _ _ := by
    rintro ⟨v, c, hc, hlen, he⟩
    exact ⟨v, c, hc, hlen, (symmDiff_comm _ _).trans he⟩
  loopless.irrefl M := by
    rintro ⟨v, c, hc, _, he⟩
    apply hc.isCircuit.ne_nil
    apply SimpleGraph.Walk.eq_nil_iff_nil.mpr
    apply SimpleGraph.Walk.edgeSet_eq_empty.mp
    simpa only [symmDiff_self, Set.bot_eq_empty] using he.symm

end PhysicsCommons.PC004168

noncomputable section

/-!
# Domino tilings of a box, flips and trits: the definitions

Everything a reader has to check by eye is in this file.
-/

namespace DominoBox

/-- A cell is a unit cube, named by its three integer coordinates. -/
abbrev Cell := ℤ × ℤ × ℤ

/-- The box with side lengths `a`, `b`, `n`: all cells `(x, y, z)` with
`0 ≤ x < a`, `0 ≤ y < b`, `0 ≤ z < n`. -/
def box (a b n : ℕ) : Finset Cell :=
  Finset.Ico (0 : ℤ) a ×ˢ Finset.Ico (0 : ℤ) b ×ˢ Finset.Ico (0 : ℤ) n

/-- The six unit vectors. -/
def units : Finset Cell :=
  {(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)}

/-- A tiling of a region `R` is a set of dominoes. A domino consists of two neighbouring
cells `c` and `c + u`. All dominoes lie in `R`, and every cell of `R` lies in exactly one. -/
def IsTiling (R : Finset Cell) (𝒯 : Finset (Finset Cell)) : Prop :=
  (∀ D ∈ 𝒯, D ⊆ R ∧ ∃ c, ∃ u ∈ units, D = {c, c + u}) ∧
  ∀ c ∈ R, ∃! D, D ∈ 𝒯 ∧ c ∈ D

/-- Two unit vectors are perpendicular if they are neither equal nor opposite. -/
def Perp (u v : Cell) : Prop := u ≠ v ∧ u ≠ -v

/-- A flip: the four cells `c`, `c + u`, `c + v`, `c + u + v` form a 2×2×1 square. Two parallel
dominoes that fill it are replaced by the other two. -/
def Flip (𝒯 𝒯' : Finset (Finset Cell)) : Prop :=
  ∃ c, ∃ u ∈ units, ∃ v ∈ units, Perp u v ∧
    {c, c + u} ∈ 𝒯 ∧ {c + v, c + v + u} ∈ 𝒯 ∧
    𝒯' = (𝒯 \ {{c, c + u}, {c + v, c + v + u}}) ∪ {{c, c + v}, {c + u, c + u + v}}

/-- A trit: `c` and `c + u + v + w` are opposite cells of a 2×2×2 cube. The other six cells form
a ring. Three dominoes that fill the ring, one in each direction, are replaced by the
other three. -/
def Trit (𝒯 𝒯' : Finset (Finset Cell)) : Prop :=
  ∃ c, ∃ u ∈ units, ∃ v ∈ units, ∃ w ∈ units, Perp u v ∧ Perp v w ∧ Perp w u ∧
    {c + u, c + u + v} ∈ 𝒯 ∧ {c + v, c + v + w} ∈ 𝒯 ∧ {c + w, c + w + u} ∈ 𝒯 ∧
    𝒯' = (𝒯 \ {{c + u, c + u + v}, {c + v, c + v + w}, {c + w, c + w + u}}) ∪
      {{c + v, c + v + u}, {c + w, c + w + v}, {c + u, c + u + w}}

/-- One move is a flip or a trit. -/
def Move (𝒯 𝒯' : Finset (Finset Cell)) : Prop := Flip 𝒯 𝒯' ∨ Trit 𝒯 𝒯'

/-- Two tilings are joined if finitely many moves lead from one to the other. -/
def Joined : Finset (Finset Cell) → Finset (Finset Cell) → Prop := Relation.ReflTransGen Move

end DominoBox

/-! # Tilings as functions: every cell points to its partner -/

namespace DominoBox

inductive Dir | E | W | N | S | U | D
  deriving DecidableEq

instance : Fintype Dir :=
  ⟨{.E, .W, .N, .S, .U, .D}, by intro x; cases x <;> decide⟩

namespace Dir
def vec : Dir → Cell
  | E => (1, 0, 0) | W => (-1, 0, 0) | N => (0, 1, 0) | S => (0, -1, 0)
  | U => (0, 0, 1) | D => (0, 0, -1)
def opp : Dir → Dir
  | E => W | W => E | N => S | S => N | U => D | D => U
def perp (d e : Dir) : Bool := d ≠ e ∧ d ≠ e.opp
@[simp] lemma opp_opp (d : Dir) : d.opp.opp = d := by cases d <;> rfl
@[simp] lemma vec_opp (d : Dir) : d.opp.vec = - d.vec := by cases d <;> rfl
lemma vec_mem (d : Dir) : d.vec ∈ units := by cases d <;> decide
lemma vec_perp {d e : Dir} (h : d.perp e = true) : Perp d.vec e.vec := by
  revert h; cases d <;> cases e <;> simp [perp, opp, Perp, vec]
end Dir

def InB (a b n : ℤ) (c : Cell) : Prop :=
  (0 ≤ c.1 ∧ c.1 < a) ∧ (0 ≤ c.2.1 ∧ c.2.1 < b) ∧ (0 ≤ c.2.2 ∧ c.2.2 < n)

lemma mem_box {a b n : ℕ} {c : Cell} : c ∈ box a b n ↔ InB a b n c := by
  simp [box, InB]

structure Valid (a b n : ℤ) (T : Cell → Dir) : Prop where
  inb : ∀ c, InB a b n c → InB a b n (c + (T c).vec)
  symm : ∀ c, InB a b n c → T (c + (T c).vec) = (T c).opp
  out : ∀ c, ¬ InB a b n c → T c = Dir.E

def dom (T : Cell → Dir) (c : Cell) : Finset Cell := {c, c + (T c).vec}

/-- The set of dominoes of a function. -/
def Phi (a b n : ℕ) (T : Cell → Dir) : Finset (Finset Cell) := (box a b n).image (dom T)

lemma valid_of_local {a b n : ℤ} {T T' : Cell → Dir} (hT : Valid a b n T) (Q : Finset Cell)
    (hQ : ∀ c ∈ Q, InB a b n c) (hoff : ∀ c, c ∉ Q → T' c = T c)
    (h1 : ∀ c ∈ Q, c + (T c).vec ∈ Q)
    (h2 : ∀ c ∈ Q, c + (T' c).vec ∈ Q ∧ T' (c + (T' c).vec) = (T' c).opp) : Valid a b n T' := by
  refine ⟨fun c hc => ?_, fun c hc => ?_, fun c hc => ?_⟩
  · by_cases h : c ∈ Q
    · exact hQ _ (h2 c h).1
    · rw [hoff c h]; exact hT.inb c hc
  · by_cases h : c ∈ Q
    · exact (h2 c h).2
    · rw [hoff c h]
      have h3 : c + (T c).vec ∉ Q := by
        intro h4
        have := h1 _ h4
        rw [hT.symm c hc] at this
        simp at this
        exact h this
      rw [hoff _ h3]; exact hT.symm c hc
  · rw [hoff c (fun h => hc (hQ c h))]; exact hT.out c hc

lemma phi_local {a b n : ℕ} {T T' : Cell → Dir} (Q : Finset Cell)
    (old new : Finset (Finset Cell))
    (hQ : ∀ c ∈ Q, InB a b n c) (hoff : ∀ c, c ∉ Q → T' c = T c)
    (h1 : ∀ c ∈ Q, dom T c ∈ old) (h2 : ∀ D ∈ old, D ⊆ Q)
    (h3 : ∀ c ∈ Q, dom T' c ∈ new) (h4 : ∀ D ∈ new, ∃ c ∈ Q, dom T' c = D) :
    Phi a b n T' = (Phi a b n T \ old) ∪ new := by
  ext D
  simp only [Phi, Finset.mem_union, Finset.mem_sdiff, Finset.mem_image]
  constructor
  · rintro ⟨c, hc, rfl⟩
    by_cases h : c ∈ Q
    · exact Or.inr (h3 c h)
    · refine Or.inl ⟨⟨c, hc, ?_⟩, fun h' => h (h2 _ h' (by simp [dom]))⟩
      simp [dom, hoff c h]
  · rintro (⟨⟨c, hc, rfl⟩, h⟩ | h)
    · have hq : c ∉ Q := fun h' => h (h1 c h')
      exact ⟨c, hc, by simp [dom, hoff c hq]⟩
    · obtain ⟨c, hc, rfl⟩ := h4 D h
      exact ⟨c, mem_box.2 (hQ c hc), rfl⟩

/-- Two functions are joined if moves lead from each one to the other. -/
def Reach (a b n : ℕ) (T T' : Cell → Dir) : Prop :=
  Joined (Phi a b n T) (Phi a b n T') ∧ Joined (Phi a b n T') (Phi a b n T)

lemma Reach.refl {a b n : ℕ} (T : Cell → Dir) : Reach a b n T T :=
  ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
lemma Reach.trans {a b n : ℕ} {T T' T'' : Cell → Dir} (h : Reach a b n T T')
    (h' : Reach a b n T' T'') : Reach a b n T T'' :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

section moves
variable {a b n : ℕ} {T : Cell → Dir}

def flipFn (T : Cell → Dir) (c : Cell) (d e : Dir) : Cell → Dir := fun x =>
  if x = c then e else if x = c + d.vec then e
  else if x = c + e.vec then e.opp else if x = c + e.vec + d.vec then e.opp else T x

lemma flip_move1 (hT : Valid a b n T) {c : Cell} {d e : Dir} (hde : d.perp e = true)
    (hc : InB a b n c) (hce : InB a b n (c + e.vec)) (h1 : T c = d) (h2 : T (c + e.vec) = d) :
    Valid a b n (flipFn T c d e) ∧ Joined (Phi a b n T) (Phi a b n (flipFn T c d e)) := by
  have h3 := hT.symm c hc
  have h4 := hT.symm _ hce
  have i3 := hT.inb c hc
  have i4 := hT.inb _ hce
  rw [h1] at h3 i3; rw [h2] at h4 i4
  have e1 : c + d.vec ≠ c := by cases d <;> simp [Dir.vec]
  have e2 : c + e.vec ≠ c := by cases e <;> simp [Dir.vec]
  have e3 : c + e.vec + d.vec ≠ c := by
    revert hde; cases d <;> cases e <;> simp [Dir.vec, Dir.perp, Dir.opp, add_assoc]
  have e4 : c + e.vec ≠ c + d.vec := by
    revert hde; cases d <;> cases e <;> simp [Dir.vec, Dir.perp, Dir.opp]
  have e5 : c + e.vec + d.vec ≠ c + d.vec := by
    rw [add_assoc]; cases d <;> cases e <;> simp [Dir.vec]
  have e6 : c + e.vec + d.vec ≠ c + e.vec := by cases d <;> simp [Dir.vec]
  have f1 : flipFn T c d e c = e := by simp [flipFn]
  have f2 : flipFn T c d e (c + d.vec) = e := by simp [flipFn]
  have f3 : flipFn T c d e (c + e.vec) = e.opp := by simp [flipFn, e2, e4]
  have f4 : flipFn T c d e (c + e.vec + d.vec) = e.opp := by simp [flipFn, e3, e5, e6]
  have hoff : ∀ x, x ∉ ({c, c + d.vec, c + e.vec, c + e.vec + d.vec} : Finset Cell) →
      flipFn T c d e x = T x := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    simp [flipFn, hx]
  have hQ : ∀ x ∈ ({c, c + d.vec, c + e.vec, c + e.vec + d.vec} : Finset Cell), InB a b n x := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro x (rfl | rfl | rfl | rfl) <;> assumption
  have comm : c + d.vec + e.vec = c + e.vec + d.vec := add_right_comm _ _ _
  have k1 : c + d.vec + -d.vec = c := by abel
  have k2 : c + e.vec + d.vec + -d.vec = c + e.vec := by abel
  have k3 : c + e.vec + -e.vec = c := by abel
  have k4 : c + e.vec + d.vec + -e.vec = c + d.vec := by abel
  refine ⟨valid_of_local hT _ hQ hoff ?_ ?_, Relation.ReflTransGen.single (Or.inl ?_)⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro x (rfl | rfl | rfl | rfl)
    · simp [h1]
    · simp [h3, k1]
    · simp [h2]
    · simp [h4, k2]
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro x (rfl | rfl | rfl | rfl)
    · simp [f1, f3]
    · simp [f2, comm, f4]
    · simp [f3, k3, f1]
    · simp [f4, k4, f2]
  · refine ⟨c, d.vec, d.vec_mem, e.vec, e.vec_mem, Dir.vec_perp hde, ?_, ?_, ?_⟩
    · exact Finset.mem_image.2 ⟨c, mem_box.2 hc, by simp [dom, h1]⟩
    · exact Finset.mem_image.2 ⟨c + e.vec, mem_box.2 hce, by simp [dom, h2]⟩
    · refine phi_local _ _ _ hQ hoff ?_ ?_ ?_ ?_
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro x (rfl | rfl | rfl | rfl)
        · simp [dom, h1]
        · simp [dom, h3, k1, Finset.pair_comm]
        · simp [dom, h2]
        · right; simp [dom, h4, k2, Finset.pair_comm]
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro D (rfl | rfl) x hx <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢ <;>
          tauto
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro x (rfl | rfl | rfl | rfl)
        · simp [dom, f1]
        · simp [dom, f2]
        · left; simp [dom, f3, k3, Finset.pair_comm]
        · right; simp [dom, f4, k4, comm, Finset.pair_comm]
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro D (rfl | rfl)
        · exact ⟨c, by simp, by simp [dom, f1]⟩
        · exact ⟨c + d.vec, by simp, by simp [dom, f2]⟩

end moves

end DominoBox

/-! # The trit on functions -/

namespace DominoBox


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
    · simp only [h1]; (repeat (first | with_reducible exact True.intro | with_reducible rfl | (refine Or.inl ?_; first | with_reducible exact True.intro | with_reducible rfl) | refine Or.inr ?_))
    · simp only [h2]; (repeat (first | with_reducible exact True.intro | with_reducible rfl | (refine Or.inl ?_; first | with_reducible exact True.intro | with_reducible rfl) | refine Or.inr ?_))
    · simp only [h3]; (repeat (first | with_reducible exact True.intro | with_reducible rfl | (refine Or.inl ?_; first | with_reducible exact True.intro | with_reducible rfl) | refine Or.inr ?_))
    · simp only [g1, Dir.vec_opp, k]; (repeat (first | with_reducible exact True.intro | with_reducible rfl | (refine Or.inl ?_; first | with_reducible exact True.intro | with_reducible rfl) | refine Or.inr ?_))
    · simp only [g2, Dir.vec_opp, k]; (repeat (first | with_reducible exact True.intro | with_reducible rfl | (refine Or.inl ?_; first | with_reducible exact True.intro | with_reducible rfl) | refine Or.inr ?_))
    · simp only [g3, Dir.vec_opp, k]; (repeat (first | with_reducible exact True.intro | with_reducible rfl | (refine Or.inl ?_; first | with_reducible exact True.intro | with_reducible rfl) | refine Or.inr ?_))
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro x (rfl | rfl | rfl | rfl | rfl | rfl)
    · simp only [f1, c3, f6]; exact ⟨by (repeat (first | with_reducible exact True.intro | with_reducible rfl | (refine Or.inl ?_; first | with_reducible exact True.intro | with_reducible rfl) | refine Or.inr ?_)), by (repeat (first | with_reducible exact True.intro | with_reducible rfl | (refine Or.inl ?_; first | with_reducible exact True.intro | with_reducible rfl) | refine Or.inr ?_))⟩
    · simp only [f2, c1, f4]; exact ⟨by (repeat (first | with_reducible exact True.intro | with_reducible rfl | (refine Or.inl ?_; first | with_reducible exact True.intro | with_reducible rfl) | refine Or.inr ?_)), by (repeat (first | with_reducible exact True.intro | with_reducible rfl | (refine Or.inl ?_; first | with_reducible exact True.intro | with_reducible rfl) | refine Or.inr ?_))⟩
    · simp only [f3, c2, f5]; exact ⟨by (repeat (first | with_reducible exact True.intro | with_reducible rfl | (refine Or.inl ?_; first | with_reducible exact True.intro | with_reducible rfl) | refine Or.inr ?_)), by (repeat (first | with_reducible exact True.intro | with_reducible rfl | (refine Or.inl ?_; first | with_reducible exact True.intro | with_reducible rfl) | refine Or.inr ?_))⟩
    · simp only [f4, Dir.vec_opp, k1, f2, Dir.opp_opp]; exact ⟨by (repeat (first | with_reducible exact True.intro | with_reducible rfl | (refine Or.inl ?_; first | with_reducible exact True.intro | with_reducible rfl) | refine Or.inr ?_)), by (repeat (first | with_reducible exact True.intro | with_reducible rfl | (refine Or.inl ?_; first | with_reducible exact True.intro | with_reducible rfl) | refine Or.inr ?_))⟩
    · simp only [f5, Dir.vec_opp, k2, f3, Dir.opp_opp]; exact ⟨by (repeat (first | with_reducible exact True.intro | with_reducible rfl | (refine Or.inl ?_; first | with_reducible exact True.intro | with_reducible rfl) | refine Or.inr ?_)), by (repeat (first | with_reducible exact True.intro | with_reducible rfl | (refine Or.inl ?_; first | with_reducible exact True.intro | with_reducible rfl) | refine Or.inr ?_))⟩
    · simp only [f6, Dir.vec_opp, k3, f1, Dir.opp_opp]; exact ⟨by (repeat (first | with_reducible exact True.intro | with_reducible rfl | (refine Or.inl ?_; first | with_reducible exact True.intro | with_reducible rfl) | refine Or.inr ?_)), by (repeat (first | with_reducible exact True.intro | with_reducible rfl | (refine Or.inl ?_; first | with_reducible exact True.intro | with_reducible rfl) | refine Or.inr ?_))⟩
  · refine ⟨c, d.vec, d.vec_mem, e.vec, e.vec_mem, f.vec, f.vec_mem, Dir.vec_perp hde,
      Dir.vec_perp hef, Dir.vec_perp hfd, ?_, ?_, ?_, ?_⟩
    · exact Finset.mem_image.2 ⟨_, mem_box.2 hd, by simp only [dom, h1]⟩
    · exact Finset.mem_image.2 ⟨_, mem_box.2 he, by simp only [dom, h2]⟩
    · exact Finset.mem_image.2 ⟨_, mem_box.2 hf, by simp only [dom, h3]⟩
    · refine phi_local _ _ _ hQ hoff ?_ ?_ ?_ ?_
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro x (rfl | rfl | rfl | rfl | rfl | rfl)
        · simp only [dom, h1]; (repeat (first | with_reducible exact True.intro | with_reducible rfl | (refine Or.inl ?_; first | with_reducible exact True.intro | with_reducible rfl) | refine Or.inr ?_))
        · simp only [dom, h2]; (repeat (first | with_reducible exact True.intro | with_reducible rfl | (refine Or.inl ?_; first | with_reducible exact True.intro | with_reducible rfl) | refine Or.inr ?_))
        · simp only [dom, h3]; (repeat (first | with_reducible exact True.intro | with_reducible rfl | (refine Or.inl ?_; first | with_reducible exact True.intro | with_reducible rfl) | refine Or.inr ?_))
        · simp only [dom, g1, Dir.vec_opp, k]; rw [Finset.pair_comm]; (repeat (first | with_reducible exact True.intro | with_reducible rfl | (refine Or.inl ?_; first | with_reducible exact True.intro | with_reducible rfl) | refine Or.inr ?_))
        · simp only [dom, g2, Dir.vec_opp, k]; rw [Finset.pair_comm]; (repeat (first | with_reducible exact True.intro | with_reducible rfl | (refine Or.inl ?_; first | with_reducible exact True.intro | with_reducible rfl) | refine Or.inr ?_))
        · simp only [dom, g3, Dir.vec_opp, k]; rw [Finset.pair_comm]; (repeat (first | with_reducible exact True.intro | with_reducible rfl | (refine Or.inl ?_; first | with_reducible exact True.intro | with_reducible rfl) | refine Or.inr ?_))
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro D (rfl | rfl | rfl) x hx <;>
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢ <;>
          rcases hx with rfl | rfl <;> (repeat (first | with_reducible exact True.intro | with_reducible rfl | (refine Or.inl ?_; first | with_reducible exact True.intro | with_reducible rfl) | refine Or.inr ?_))
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro x (rfl | rfl | rfl | rfl | rfl | rfl)
        · simp only [dom, f1]; (repeat (first | with_reducible exact True.intro | with_reducible rfl | (refine Or.inl ?_; first | with_reducible exact True.intro | with_reducible rfl) | refine Or.inr ?_))
        · simp only [dom, f2]; (repeat (first | with_reducible exact True.intro | with_reducible rfl | (refine Or.inl ?_; first | with_reducible exact True.intro | with_reducible rfl) | refine Or.inr ?_))
        · simp only [dom, f3]; (repeat (first | with_reducible exact True.intro | with_reducible rfl | (refine Or.inl ?_; first | with_reducible exact True.intro | with_reducible rfl) | refine Or.inr ?_))
        · simp only [dom, f4, Dir.vec_opp, k1]; rw [Finset.pair_comm, ← c1]; (repeat (first | with_reducible exact True.intro | with_reducible rfl | (refine Or.inl ?_; first | with_reducible exact True.intro | with_reducible rfl) | refine Or.inr ?_))
        · simp only [dom, f5, Dir.vec_opp, k2]; rw [Finset.pair_comm, ← c2]; (repeat (first | with_reducible exact True.intro | with_reducible rfl | (refine Or.inl ?_; first | with_reducible exact True.intro | with_reducible rfl) | refine Or.inr ?_))
        · simp only [dom, f6, Dir.vec_opp, k3]; rw [Finset.pair_comm, ← c3]; (repeat (first | with_reducible exact True.intro | with_reducible rfl | (refine Or.inl ?_; first | with_reducible exact True.intro | with_reducible rfl) | refine Or.inr ?_))
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro D (rfl | rfl | rfl)
        · exact ⟨c + e.vec, by (repeat (first | with_reducible exact True.intro | with_reducible rfl | (refine Or.inl ?_; first | with_reducible exact True.intro | with_reducible rfl) | refine Or.inr ?_)), by simp only [dom, f2]⟩
        · exact ⟨c + f.vec, by (repeat (first | with_reducible exact True.intro | with_reducible rfl | (refine Or.inl ?_; first | with_reducible exact True.intro | with_reducible rfl) | refine Or.inr ?_)), by simp only [dom, f3]⟩
        · exact ⟨c + d.vec, by (repeat (first | with_reducible exact True.intro | with_reducible rfl | (refine Or.inl ?_; first | with_reducible exact True.intro | with_reducible rfl) | refine Or.inr ?_)), by simp only [dom, f1]⟩

end moves
end DominoBox

/-!
# The local rules of the flow

A site of the base carries two directions, `p` in the lower and `q` in the upper floor of a slab.
`val` is the flow through a corner of a site, split by a sign. The sign is the parity of the number
of dominoes that cross the neighbouring side of the site, shifted by one for horizontal sides.
-/

namespace DominoBox

inductive Corner | NE | NW | SW | SE
  deriving DecidableEq

namespace Corner
instance : Fintype Corner := ⟨{.NE, .NW, .SW, .SE}, by intro x; cases x <;> decide⟩
/-- the vertex of the site `(x, y)` at this corner is `(x, y) + off` -/
def off : Corner → ℤ × ℤ
  | NE => (1, 1) | NW => (0, 1) | SW => (0, 0) | SE => (1, 0)
/-- the side of the site before the corner (clockwise, seen from the vertex) -/
def cw : Corner → Dir
  | NE => .N | NW => .W | SW => .S | SE => .E
/-- the side of the site after the corner -/
def ccw : Corner → Dir
  | NE => .E | NW => .N | SW => .W | SE => .S
/-- is the side `cw` a horizontal line? -/
def tau : Corner → Bool
  | NE => true | NW => false | SW => true | SE => false
end Corner

/-- number of the two dominoes that point to side `d` -/
def nn (p q d : Dir) : ℕ := (if p = d then 1 else 0) + (if q = d then 1 else 0)

/-- number of the two dominoes that point to one of the two sides at corner `k` -/
def deg (p q : Dir) (k : Corner) : ℕ := nn p q k.cw + nn p q k.ccw

/-- the flow with sign `s` through a corner between sides crossed by `n1` and `n2` dominoes:
`1` is a line that leaves the site, `-1` a line that enters it -/
def endv (blk tau : Bool) (n1 n2 : ℕ) (s : Bool) : ℤ :=
  if n1 + n2 = 0 then
    (if blk then (if s = (n1.bodd ^^ tau) then 1 else 0)
     else (if s = (n2.bodd ^^ !tau) then -1 else 0))
  else if n1 + n2 = 2 then
    (if blk then (if s = (n2.bodd ^^ !tau) then -1 else 0)
     else (if s = (n1.bodd ^^ tau) then 1 else 0))
  else 0

def val (blk : Bool) (p q : Dir) (k : Corner) (s : Bool) : ℤ :=
  endv blk k.tau (nn p q k.cw) (nn p q k.ccw) s

def Dir.hor (d : Dir) : Bool := d ≠ .U ∧ d ≠ .D

/-- Conservation at a vertex with four sites around it, for each sign. -/
lemma vertex4 : ∀ (b s : Bool) (e n w u : Fin 3), e.1 + n.1 ≤ 2 → n.1 + w.1 ≤ 2 → w.1 + u.1 ≤ 2 →
    u.1 + e.1 ≤ 2 → endv b true e n s + endv (!b) false n w s + endv b true w u s +
      endv (!b) false u e s = 0 := by decide

/-- In a site covered by two horizontal dominoes each sign has at most one line, and it passes
through. -/
lemma val_cov : ∀ (b : Bool) (p q : Dir), p.hor = true → q.hor = true → ∀ s,
    (∀ k, val b p q k s = 0) ∨
    ∃ ki ko, ∀ k, val b p q k s = (if k = ki then 1 else 0) - (if k = ko then 1 else 0) := by
  decide

lemma val_deg : ∀ (b : Bool) (p q : Dir) (k : Corner) (s : Bool),
    (val b p q k s = 1 → deg p q k = if b then 0 else 2) ∧
    (val b p q k s = -1 → deg p q k = if b then 2 else 0) ∧
    (val b p q k s = 1 ∨ val b p q k s = -1 ∨ val b p q k s = 0) := by decide

/-- black charges only send lines out, white charges only take lines in -/
lemma val_charge : ∀ (p q : Dir) (k : Corner) (s : Bool), (p.hor = false ∨ q.hor = false) →
    0 ≤ val true p q k s ∧ val false p q k s ≤ 0 := by decide

/-- two half lines for each hole cell and for each cell of a vertical domino -/
lemma val_sum : ∀ (p q : Dir),
    ((∑ k, ∑ s, val true p q k s : ℤ) =
      2 * ((if p.hor then 0 else 1) + (if q.hor then 0 else 1))) ∧
    ((∑ k, ∑ s, val false p q k s : ℤ) =
      -2 * ((if p.hor then 0 else 1) + (if q.hor then 0 else 1))) := by decide

/-- the sign of a line at a black site, near a side that a domino crosses -/
lemma sign_black : ∀ (p q : Dir) (k : Corner) (s : Bool), val true p q k s = -1 →
    (1 ≤ nn p q .E → (k = .NE ∧ s = (nn p q .E).bodd) ∨ (k = .SE ∧ s = !(nn p q .E).bodd)) ∧
    (1 ≤ nn p q .W → (k = .NW ∧ s = !(nn p q .W).bodd) ∨ (k = .SW ∧ s = (nn p q .W).bodd)) ∧
    (1 ≤ nn p q .N → (k = .NE ∧ s = (nn p q .N).bodd) ∨ (k = .NW ∧ s = !(nn p q .N).bodd)) ∧
    (1 ≤ nn p q .S → (k = .SE ∧ s = !(nn p q .S).bodd) ∨ (k = .SW ∧ s = (nn p q .S).bodd)) := by
  decide

end DominoBox

/-!
# Three moves in a slab

A slab consists of the floors `z` and `z + 1`. `Step`, `birth` and `meet` are the three moves of
the proof. Each is one or two flips or one trit.
-/

namespace DominoBox

abbrev Site := ℤ × ℤ

/-- the cell of the site `t` in floor `z` -/
def cell (t : Site) (z : ℤ) : Cell := (t.1, t.2, z)

/-- horizontal shift of a site -/
def Dir.sh (d : Dir) : Site := (d.vec.1, d.vec.2.1)

lemma cell_add {t : Site} {z : ℤ} {d : Dir} (h : d.hor = true) :
    cell t z + d.vec = cell (t + d.sh) z := by
  revert h; cases d <;> simp [cell, Dir.vec, Dir.sh, Dir.hor]

lemma cell_U (t : Site) (z : ℤ) : cell t z + Dir.U.vec = cell t (z + 1) := by
  simp [cell, Dir.vec]
lemma cell_D (t : Site) (z : ℤ) : cell t (z + 1) + Dir.D.vec = cell t z := by
  simp [cell, Dir.vec]
lemma cell_inj {t t' : Site} {z z' : ℤ} : cell t z = cell t' z' ↔ t = t' ∧ z = z' := by
  simp [cell, Prod.ext_iff, and_assoc]
lemma cell_surj (c : Cell) : ∃ t z, c = cell t z := ⟨(c.1, c.2.1), c.2.2, rfl⟩

def InR (a b : ℤ) (t : Site) : Prop := (0 ≤ t.1 ∧ t.1 < a) ∧ (0 ≤ t.2 ∧ t.2 < b)

lemma inB_cell {a b n : ℤ} {t : Site} {z : ℤ} :
    InB a b n (cell t z) ↔ InR a b t ∧ 0 ≤ z ∧ z < n := by
  simp [InB, InR, cell, and_assoc]

/-- `T'` differs from `T` only in the two floors of the slab, only at sites of `l` and at sites
whose partner lies in `l`. -/
def Fr (z : ℤ) (l : List Site) (T T' : Cell → Dir) : Prop :=
  (∀ t i, i ≠ z → i ≠ z + 1 → T' (cell t i) = T (cell t i)) ∧
  ∀ t i, t ∉ l → t + (T (cell t i)).sh ∉ l → T' (cell t i) = T (cell t i)

lemma Fr.refl (z : ℤ) (l : List Site) (T : Cell → Dir) : Fr z l T T :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

lemma Fr.trans {z : ℤ} {l : List Site} {T T' T'' : Cell → Dir} (h : Fr z l T T')
    (h' : Fr z l T' T'') : Fr z l T T'' := by
  refine ⟨fun t i h1 h2 => (h'.1 t i h1 h2).trans (h.1 t i h1 h2), fun t i h1 h2 => ?_⟩
  have e := h.2 t i h1 h2
  rw [← e]; exact h'.2 t i h1 (by rw [e]; exact h2)

lemma Fr.mono {z : ℤ} {l l' : List Site} {T T' : Cell → Dir} (h : Fr z l T T')
    (hl : ∀ t ∈ l, t ∈ l') : Fr z l' T T' :=
  ⟨h.1, fun t i h1 h2 => h.2 t i (fun h' => h1 (hl _ h')) (fun h' => h2 (hl _ h'))⟩

/-- the site has a vertical domino of the slab -/
def Vert (T : Cell → Dir) (z : ℤ) (t : Site) : Prop := T (cell t z) = .U

section
variable {a b n : ℕ} {T : Cell → Dir} {z : ℤ}

lemma vert_up (hT : Valid a b n T) (hz : 0 ≤ z) (hn : z + 1 < n) {t : Site} (ht : InR a b t) :
    T (cell t z) = .U ↔ T (cell t (z + 1)) = .D := by
  have h1 := hT.symm (cell t z) (inB_cell.2 ⟨ht, hz, by omega⟩)
  have h2 := hT.symm (cell t (z + 1)) (inB_cell.2 ⟨ht, by omega, hn⟩)
  constructor <;> intro h
  · rw [h, cell_U] at h1; simpa [Dir.opp] using h1
  · rw [h, cell_D] at h2; simpa [Dir.opp] using h2

/-- partner of a horizontal cell -/
lemma partner (hT : Valid a b n T) {t : Site} {i : ℤ} (hi : 0 ≤ i ∧ i < n) (ht : InR a b t)
    (h : (T (cell t i)).hor = true) :
    InR a b (t + (T (cell t i)).sh) ∧
      T (cell (t + (T (cell t i)).sh) i) = (T (cell t i)).opp := by
  have h1 := hT.symm (cell t i) (inB_cell.2 ⟨ht, hi⟩)
  have h2 := hT.inb (cell t i) (inB_cell.2 ⟨ht, hi⟩)
  rw [cell_add h] at h1 h2
  exact ⟨(inB_cell.1 h2).1, h1⟩

end
end DominoBox

/-! # `meet`, `birth` and `step` -/

namespace DominoBox

lemma flip_vals (T : Cell → Dir) (c : Cell) {d e : Dir} (hde : d.perp e = true) :
    flipFn T c d e c = e ∧ flipFn T c d e (c + d.vec) = e ∧
    flipFn T c d e (c + e.vec) = e.opp ∧ flipFn T c d e (c + e.vec + d.vec) = e.opp ∧
    ∀ x, x ≠ c → x ≠ c + d.vec → x ≠ c + e.vec → x ≠ c + e.vec + d.vec →
      flipFn T c d e x = T x := by
  have e1 : c + d.vec ≠ c := by cases d <;> simp [Dir.vec]
  have e2 : c + e.vec ≠ c := by cases e <;> simp [Dir.vec]
  have e3 : c + e.vec + d.vec ≠ c := by
    revert hde; cases d <;> cases e <;> simp [Dir.vec, Dir.perp, Dir.opp, add_assoc]
  have e4 : c + e.vec ≠ c + d.vec := by
    revert hde; cases d <;> cases e <;> simp [Dir.vec, Dir.perp, Dir.opp]
  have e5 : c + e.vec + d.vec ≠ c + d.vec := by
    rw [add_assoc]; cases d <;> cases e <;> simp [Dir.vec]
  have e6 : c + e.vec + d.vec ≠ c + e.vec := by cases d <;> simp [Dir.vec]
  refine ⟨by simp [flipFn], by simp [flipFn], by simp [flipFn, e2, e4],
    by simp [flipFn, e3, e5, e6], fun x h1 h2 h3 h4 => by simp [flipFn, h1, h2, h3, h4]⟩

lemma trit_vals (T : Cell → Dir) (c : Cell) {d e f : Dir} (hde : d.perp e = true)
    (hef : e.perp f = true) (hfd : f.perp d = true) :
    tritFn T c d e f (c + d.vec) = f ∧ tritFn T c d e f (c + e.vec) = d ∧
    tritFn T c d e f (c + f.vec) = e ∧ tritFn T c d e f (c + d.vec + e.vec) = d.opp ∧
    tritFn T c d e f (c + e.vec + f.vec) = e.opp ∧
    tritFn T c d e f (c + f.vec + d.vec) = f.opp ∧
    ∀ x, x ≠ c + d.vec → x ≠ c + e.vec → x ≠ c + f.vec → x ≠ c + d.vec + e.vec →
      x ≠ c + e.vec + f.vec → x ≠ c + f.vec + d.vec → tritFn T c d e f x = T x := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15⟩ :=
    trit_ne d e f hde hef hfd
  refine ⟨by simp [tritFn], by simp [tritFn, n1], by simp [tritFn, n2, n3], ?_, ?_, ?_,
    fun x h1 h2 h3 h4 h5 h6 => by simp [tritFn, h1, h2, h3, h4, h5, h6]⟩
  · simp only [tritFn, add_assoc, add_right_inj, n4, n5, n6, if_true, if_false]
  · simp only [tritFn, add_assoc, add_right_inj, n7, n8, n9, n10, if_true, if_false]
  · simp only [tritFn, add_assoc, add_right_inj, n11, n12, n13, n14, n15, if_true, if_false]

lemma hor_perp_U {d : Dir} (h : d.hor = true) : Dir.U.perp d = true ∧ d.perp .U = true := by
  revert h; cases d <;> decide
lemma hor_opp {d : Dir} (h : d.hor = true) : d.opp.hor = true := by
  revert h; cases d <;> decide
lemma hor_ne {d : Dir} (h : d.hor = true) : d ≠ .U ∧ d ≠ .D := by
  revert h; cases d <;> decide
lemma sh_opp (d : Dir) : d.opp.sh = - d.sh := by cases d <;> rfl
lemma sh_ne {d : Dir} (h : d.hor = true) : d.sh ≠ 0 := by revert h; cases d <;> decide
lemma perp_symm {d e : Dir} (h : d.perp e = true) : e.perp d = true := by
  revert h; cases d <;> cases e <;> decide
lemma perp_opp {d e : Dir} (h : d.perp e = true) : d.opp.perp e = true := by
  revert h; cases d <;> cases e <;> decide

/-- a flip and its inverse -/
lemma flip_move {a b n : ℕ} {T : Cell → Dir} (hT : Valid a b n T) {c : Cell} {d e : Dir}
    (hde : d.perp e = true) (hc : InB a b n c) (hce : InB a b n (c + e.vec)) (h1 : T c = d)
    (h2 : T (c + e.vec) = d) :
    Valid a b n (flipFn T c d e) ∧ Reach a b n T (flipFn T c d e) := by
  obtain ⟨hV, hJ⟩ := flip_move1 hT hde hc hce h1 h2
  obtain ⟨v1, v2, v3, v4, v5⟩ := flip_vals T c hde
  have hed : e.perp d = true := perp_symm hde
  have hcd : InB a b n (c + d.vec) := by have := hT.inb c hc; rwa [h1] at this
  have s1 := hT.symm c hc
  have s2 := hT.symm _ hce
  rw [h1] at s1; rw [h2] at s2
  obtain ⟨-, hJ'⟩ := flip_move1 hV hed hc hcd v1 v2
  obtain ⟨w1, w2, w3, w4, w5⟩ := flip_vals (flipFn T c d e) c hed
  have back : flipFn (flipFn T c d e) c e d = T := by
    funext x
    by_cases k1 : x = c
    · rw [k1, w1, h1]
    by_cases k2 : x = c + d.vec
    · rw [k2, w3, s1]
    by_cases k3 : x = c + e.vec
    · rw [k3, w2, h2]
    by_cases k4 : x = c + e.vec + d.vec
    · rw [k4, s2, add_right_comm, w4]
    rw [w5 x k1 k3 k2 (by rwa [add_right_comm]), v5 x k1 k2 k3 k4]
  rw [back] at hJ'
  exact ⟨hV, hJ, hJ'⟩

/-- a trit and its inverse -/
lemma trit_move {a b n : ℕ} {T : Cell → Dir} (hT : Valid a b n T) {c : Cell} {d e f : Dir}
    (hde : d.perp e = true) (hef : e.perp f = true) (hfd : f.perp d = true)
    (hd : InB a b n (c + d.vec)) (he : InB a b n (c + e.vec)) (hf : InB a b n (c + f.vec))
    (h1 : T (c + d.vec) = e) (h2 : T (c + e.vec) = f) (h3 : T (c + f.vec) = d) :
    Valid a b n (tritFn T c d e f) ∧ Reach a b n T (tritFn T c d e f) := by
  obtain ⟨hV, hJ⟩ := trit_move1 hT hde hef hfd hd he hf h1 h2 h3
  obtain ⟨v1, v2, v3, v4, v5, v6, v7⟩ := trit_vals T c hde hef hfd
  have s1 := hT.symm _ hd
  have s2 := hT.symm _ he
  have s3 := hT.symm _ hf
  rw [h1] at s1; rw [h2] at s2; rw [h3] at s3
  have g1 := perp_symm hde
  have g2 := perp_symm hfd
  have g3 := perp_symm hef
  obtain ⟨-, hJ'⟩ := trit_move1 hV g1 g2 g3 he hd hf v2 v1 v3
  obtain ⟨w1, w2, w3, w4, w5, w6, w7⟩ := trit_vals (tritFn T c d e f) c g1 g2 g3
  have back : tritFn (tritFn T c d e f) c e d f = T := by
    funext x
    by_cases k1 : x = c + d.vec
    · rw [k1, w2, h1]
    by_cases k2 : x = c + e.vec
    · rw [k2, w1, h2]
    by_cases k3 : x = c + f.vec
    · rw [k3, w3, h3]
    by_cases k4 : x = c + d.vec + e.vec
    · rw [k4, s1, add_right_comm, w4]
    by_cases k5 : x = c + e.vec + f.vec
    · rw [k5, s2, add_right_comm, w6]
    by_cases k6 : x = c + f.vec + d.vec
    · rw [k6, s3, add_right_comm, w5]
    rw [w7 x k2 k1 k3 (by rwa [add_right_comm]) (by rwa [add_right_comm]) (by rwa [add_right_comm]),
      v7 x k1 k2 k3 k4 k5 k6]
  rw [back] at hJ'
  exact ⟨hV, hJ, hJ'⟩

/-- result of some moves in the slab: reachable, changed only near `l`, with verticals `P` -/
structure Res (a b n : ℕ) (z : ℤ) (l : List Site) (T T' : Cell → Dir) (P : Site → Prop) :
    Prop where
  valid : Valid a b n T'
  reach : Reach a b n T T'
  fr : Fr z l T T'
  vert : ∀ s, Vert T' z s ↔ P s

section
variable {a b n : ℕ} {T : Cell → Dir} {z : ℤ}

/-- two neighbouring verticals become two horizontal dominoes -/
lemma meet (hT : Valid a b n T) (hz : 0 ≤ z) (hn : z + 1 < n) {l : List Site} {t : Site} {d : Dir}
    (hd : d.hor = true) (ht : InR a b t) (ht' : InR a b (t + d.sh))
    (hl : t ∈ l) (hl' : t + d.sh ∈ l) (h1 : Vert T z t) (h2 : Vert T z (t + d.sh)) :
    ∃ T', Res a b n z l T T' (fun s => Vert T z s ∧ s ≠ t ∧ s ≠ t + d.sh) ∧
      T' (cell t z) = d ∧ T' (cell t (z + 1)) = d := by
  have hp := (hor_perp_U hd).1
  obtain ⟨hV, hR⟩ := flip_move (c := cell t z) hT hp (inB_cell.2 ⟨ht, hz, by omega⟩)
    (by rw [cell_add hd]; exact inB_cell.2 ⟨ht', hz, by omega⟩) h1 (by rw [cell_add hd]; exact h2)
  obtain ⟨v1, v2, v3, v4, v5⟩ := flip_vals T (cell t z) hp
  rw [cell_U] at v2
  rw [cell_add hd] at v3
  rw [cell_add hd, cell_U] at v4
  have v5' : ∀ s i, ¬ ((s = t ∨ s = t + d.sh) ∧ (i = z ∨ i = z + 1)) →
      flipFn T (cell t z) .U d (cell s i) = T (cell s i) := by
    intro s i h
    apply v5 <;> intro h0 <;> apply h <;> simp only [cell_U, cell_add hd, cell_inj] at h0 <;>
      simp only [h0, true_or, or_true, and_self]
  refine ⟨_, ⟨hV, hR, ⟨fun s i h3 h4 => v5' s i (fun h => h.2.elim h3 h4), fun s i h3 h4 => v5' s i ?_⟩,
    fun s => ?_⟩, v1, v2⟩
  · rintro ⟨rfl | rfl, -⟩
    exacts [h3 hl, h3 hl']
  · by_cases h3 : s = t
    · subst h3; simp [Vert, v1, (hor_ne hd).1]
    · by_cases h4 : s = t + d.sh
      · subst h4; simp [Vert, v3, (hor_ne (hor_opp hd)).1]
      · simp only [Vert]; rw [v5' s z (fun h => h.1.elim h3 h4)]
        exact ⟨fun h => ⟨h, h3, h4⟩, fun h => h.1⟩

/-- a stack of two dominoes becomes two verticals -/
lemma unstack (hT : Valid a b n T) (hz : 0 ≤ z) (hn : z + 1 < n) {l : List Site} {t : Site}
    {d : Dir} (hd : d.hor = true) (ht : InR a b t) (ht' : InR a b (t + d.sh))
    (hl : t ∈ l ∨ t + d.sh ∈ l) (h1 : T (cell t z) = d) (h2 : T (cell t (z + 1)) = d) :
    ∃ T', Res a b n z l T T' (fun s => Vert T z s ∨ s = t ∨ s = t + d.sh) ∧
      ∀ s i, ¬ ((s = t ∨ s = t + d.sh) ∧ (i = z ∨ i = z + 1)) → T' (cell s i) = T (cell s i) := by
  have hp := (hor_perp_U hd).2
  obtain ⟨hV, hR⟩ := flip_move (c := cell t z) hT hp (inB_cell.2 ⟨ht, hz, by omega⟩)
    (by rw [cell_U]; exact inB_cell.2 ⟨ht, by omega, hn⟩) h1 (by rw [cell_U]; exact h2)
  obtain ⟨v1, v2, v3, v4, v5⟩ := flip_vals T (cell t z) hp
  rw [cell_add hd] at v2
  rw [cell_U] at v3
  rw [cell_U, cell_add hd] at v4
  have v5' : ∀ s i, ¬ ((s = t ∨ s = t + d.sh) ∧ (i = z ∨ i = z + 1)) →
      flipFn T (cell t z) d .U (cell s i) = T (cell s i) := by
    intro s i h
    apply v5 <;> intro h0 <;> apply h <;> simp only [cell_U, cell_add hd, cell_inj] at h0 <;>
      simp only [h0, true_or, or_true, and_self]
  have p1 := (partner hT ⟨hz, by omega⟩ ht (by rw [h1]; exact hd)).2
  have p2 := (partner hT ⟨by omega, hn⟩ ht (by rw [h2]; exact hd)).2
  rw [h1] at p1; rw [h2] at p2
  have back : t + d.sh + d.opp.sh = t := by rw [sh_opp]; abel
  refine ⟨_, ⟨hV, hR, ⟨fun s i h3 h4 => v5' s i (fun h => h.2.elim h3 h4), fun s i h3 h4 => v5' s i ?_⟩,
    fun s => ?_⟩, v5'⟩
  · rintro ⟨rfl | rfl, rfl | rfl⟩
    · rw [h1] at h4; exact hl.elim h3 h4
    · rw [h2] at h4; exact hl.elim h3 h4
    · rw [p1, back] at h4; exact hl.elim h4 h3
    · rw [p2, back] at h4; exact hl.elim h4 h3
  · by_cases h3 : s = t
    · subst h3; simp [Vert, v1]
    · by_cases h4 : s = t + d.sh
      · subst h4; simp [Vert, v2]
      · simp only [Vert]; rw [v5' s z (fun h => h.1.elim h3 h4)]; simp [h3, h4]

/-- a flip inside one floor: `t` and `t + d` both point to `e`, afterwards they are joined -/
lemma turnFloor (hT : Valid a b n T) {i : ℤ} (hi : 0 ≤ i ∧ i < n) (hiz : i = z ∨ i = z + 1)
    {l : List Site} {t : Site} {d e : Dir}
    (hd : d.hor = true) (he : e.hor = true) (hp : e.perp d = true)
    (ht : InR a b t) (ht' : InR a b (t + d.sh))
    (hl : t ∈ l) (hl' : t + d.sh ∈ l)
    (h1 : T (cell t i) = e) (h2 : T (cell (t + d.sh) i) = e) :
    ∃ T', Res a b n z l T T' (Vert T z) ∧ T' (cell t i) = d ∧ T' (cell (t + d.sh) i) = d.opp ∧
      ∀ s j, j ≠ i → T' (cell s j) = T (cell s j) := by
  obtain ⟨hV, hR⟩ := flip_move (c := cell t i) hT hp (inB_cell.2 ⟨ht, hi⟩)
    (by rw [cell_add hd]; exact inB_cell.2 ⟨ht', hi⟩) h1 (by rw [cell_add hd]; exact h2)
  obtain ⟨v1, v2, v3, v4, v5⟩ := flip_vals T (cell t i) hp
  rw [cell_add he] at v2
  rw [cell_add hd] at v3
  rw [cell_add hd, cell_add he] at v4
  have v5' : ∀ s j, ¬ ((s = t ∨ s = t + d.sh ∨ s = t + e.sh ∨ s = t + d.sh + e.sh) ∧ j = i) →
      flipFn T (cell t i) e d (cell s j) = T (cell s j) := by
    intro s j h
    apply v5 <;> intro h0 <;> apply h <;> simp only [cell_add he, cell_add hd, cell_inj] at h0 <;>
      simp only [h0, true_or, or_true, and_self]
  have p1 := (partner hT hi ht (by rw [h1]; exact he)).2
  have p2 := (partner hT hi ht' (by rw [h2]; exact he)).2
  rw [h1] at p1; rw [h2] at p2
  have back (s : Site) : s + e.sh + e.opp.sh = s := by rw [sh_opp]; abel
  refine ⟨_, ⟨hV, hR, ⟨fun s j h3 h4 => v5' s j ?_, fun s j h3 h4 => v5' s j ?_⟩, fun s => ?_⟩,
    v1, v3, fun s j hj => v5' s j (fun h => hj h.2)⟩
  · rintro ⟨-, rfl⟩; exact hiz.elim h3 h4
  · rintro ⟨rfl | rfl | rfl | rfl, rfl⟩
    · exact h3 hl
    · exact h3 hl'
    · rw [p1, back] at h4; exact h4 hl
    · rw [p2, back] at h4; exact h4 hl'
  · by_cases hj : z = i
    · subst hj
      have a1 := (hor_ne hd).1
      have a2 := (hor_ne (hor_opp hd)).1
      have a3 := (hor_ne he).1
      have a4 := (hor_ne (hor_opp he)).1
      by_cases q1 : s = t
      · subst q1; simp [Vert, v1, h1, a1, a3]
      by_cases q2 : s = t + d.sh
      · subst q2; simp [Vert, v3, h2, a2, a3]
      by_cases q3 : s = t + e.sh
      · subst q3; simp [Vert, v2, p1, a1, a4]
      by_cases q4 : s = t + d.sh + e.sh
      · subst q4; simp [Vert, v4, p2, a2, a4]
      simp only [Vert]; rw [v5' s z (fun h => h.1.elim q1 (·.elim q2 (·.elim q3 q4)))]
    · simp only [Vert]; rw [v5' s z (fun h => hj h.2)]

end
end DominoBox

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

/-!
# Tilings without vertical dominoes

In a box with even side `a` every tiling without vertical dominoes is joined by flips to the one
whose dominoes all have direction `x`. This is the case of rectangles (Thurston), done by a direct
induction: two dominoes in direction `y` side by side, with only `x`-dominoes between them, can be
brought together and turned.
-/

namespace DominoBox

/-- A closed row segment covered by `x`-dominoes has even length. -/
lemma seg_even (f : ℤ → Dir) : ∀ (g : ℕ) (l r : ℤ), r - l = g + 1 →
    (∀ x, l < x → x < r → (f x = .E ∧ x + 1 < r ∧ f (x + 1) = .W) ∨
      (f x = .W ∧ l < x - 1 ∧ f (x - 1) = .E)) → g % 2 = 0
  | 0, _, _, _, _ => rfl
  | 1, l, r, h, hx => by
    exfalso
    rcases hx (l + 1) (by omega) (by omega) with ⟨-, h1, -⟩ | ⟨-, h1, -⟩ <;> omega
  | g + 2, l, r, h, hx => by
    have h1 : f (l + 1) = .E ∧ f (l + 2) = .W := by
      rcases hx (l + 1) (by omega) (by omega) with ⟨h1, -, h2⟩ | ⟨-, h1, -⟩
      · exact ⟨h1, by rw [← h2]; congr 1; ring⟩
      · omega
    have := seg_even f g (l + 2) r (by push_cast at h ⊢; omega) (by
      intro x h2 h3
      rcases hx x (by omega) h3 with h4 | ⟨h4, h5, h6⟩
      · exact Or.inl h4
      · refine Or.inr ⟨h4, ?_, h6⟩
        by_contra h7
        have : x - 1 = l + 2 := by omega
        rw [this, h1.2] at h6; simp at h6)
    omega

/-- In a closed row segment of even length with some `S` there are two consecutive ones. -/
lemma seg_pair (f : ℤ → Dir) (l r : ℤ) (hlr : (r - l) % 2 = 1)
    (hx : ∀ x, l < x → x < r → (f x = .E ∧ x + 1 < r ∧ f (x + 1) = .W) ∨
      (f x = .W ∧ l < x - 1 ∧ f (x - 1) = .E) ∨ f x = .S)
    (hs : ∃ x, l < x ∧ x < r ∧ f x = .S) :
    ∃ x1 x2, l < x1 ∧ x1 < x2 ∧ x2 < r ∧ f x1 = .S ∧ f x2 = .S ∧
      ∀ x, x1 < x → x < x2 → f x ≠ .S := by
  classical
  -- the first `S` after a given place
  have first : ∀ m, (∃ x, m < x ∧ x < r ∧ f x = .S) →
      ∃ x, m < x ∧ x < r ∧ f x = .S ∧ ∀ y, m < y → y < x → f y ≠ .S := by
    rintro m ⟨x, h1, h2, h3⟩
    have h : ∃ k : ℕ, m + 1 + k < r ∧ f (m + 1 + k) = .S :=
      ⟨(x - m - 1).toNat, by rw [Int.toNat_of_nonneg (by omega)]; constructor
                             · omega
                             · rw [← h3]; congr 1; ring⟩
    refine ⟨m + 1 + Nat.find h, by omega, (Nat.find_spec h).1, (Nat.find_spec h).2, ?_⟩
    intro y h4 h5 h6
    have h7 := (Nat.find_spec h).1
    have := Nat.find_min h (m := (y - m - 1).toNat) (by omega)
    apply this
    rw [Int.toNat_of_nonneg (by omega)]
    have e : m + 1 + (y - m - 1) = y := by ring
    rw [e]; exact ⟨by omega, h6⟩
  obtain ⟨x1, h1, h2, h3, h4⟩ := first l hs
  have p1 := seg_even f (x1 - l - 1).toNat l x1 (by omega) (by
    intro x h5 h6
    rcases hx x h5 (by omega) with ⟨h7, h8, h9⟩ | h7 | h7
    · refine Or.inl ⟨h7, ?_, h9⟩
      by_contra h10
      have : x + 1 = x1 := by omega
      rw [this, h3] at h9; simp at h9
    · exact Or.inr h7
    · exact absurd h7 (h4 x h5 h6))
  by_cases hs2 : ∃ x, x1 < x ∧ x < r ∧ f x = .S
  · obtain ⟨x2, k1, k2, k3, k4⟩ := first x1 hs2
    exact ⟨x1, x2, h1, k1, k2, h3, k3, k4⟩
  · exfalso
    have p2 := seg_even f (r - x1 - 1).toNat x1 r (by omega) (by
      intro x h5 h6
      rcases hx x (by omega) h6 with h7 | ⟨h7, h8, h9⟩ | h7
      · exact Or.inl h7
      · refine Or.inr ⟨h7, ?_, h9⟩
        by_contra h10
        have : x - 1 = x1 := by omega
        rw [this, h3] at h9; simp at h9
      · exact absurd ⟨x, h5, h6, h7⟩ hs2)
    omega

def Flat (a b n : ℤ) (T : Cell → Dir) : Prop := ∀ c, InB a b n c → T c ≠ .U ∧ T c ≠ .D

/-- number of `y`-dominoes -/
def cntN (a b n : ℕ) (T : Cell → Dir) : ℤ := ∑ c ∈ box a b n, if T c = .N then 1 else 0

section
variable {a b n : ℕ} {T : Cell → Dir}

lemma rowE (hT : Valid a b n T) {x y z : ℤ} (h : InB a b n (x, y, z)) (e : T (x, y, z) = .E) :
    InB a b n (x + 1, y, z) ∧ T (x + 1, y, z) = .W := by
  have h1 := hT.inb _ h; have h2 := hT.symm _ h
  rw [e] at h1 h2; simpa [Dir.vec, Dir.opp] using And.intro h1 h2
lemma rowW (hT : Valid a b n T) {x y z : ℤ} (h : InB a b n (x, y, z)) (e : T (x, y, z) = .W) :
    InB a b n (x - 1, y, z) ∧ T (x - 1, y, z) = .E := by
  have h1 := hT.inb _ h; have h2 := hT.symm _ h
  rw [e] at h1 h2; simpa [Dir.vec, Dir.opp, ← sub_eq_add_neg] using And.intro h1 h2
lemma rowN (hT : Valid a b n T) {x y z : ℤ} (h : InB a b n (x, y, z)) (e : T (x, y, z) = .N) :
    InB a b n (x, y + 1, z) ∧ T (x, y + 1, z) = .S := by
  have h1 := hT.inb _ h; have h2 := hT.symm _ h
  rw [e] at h1 h2; simpa [Dir.vec, Dir.opp] using And.intro h1 h2
lemma rowS (hT : Valid a b n T) {x y z : ℤ} (h : InB a b n (x, y, z)) (e : T (x, y, z) = .S) :
    InB a b n (x, y - 1, z) ∧ T (x, y - 1, z) = .N := by
  have h1 := hT.inb _ h; have h2 := hT.symm _ h
  rw [e] at h1 h2; simpa [Dir.vec, Dir.opp, ← sub_eq_add_neg] using And.intro h1 h2

/-- two neighbouring `y`-dominoes are turned -/
lemma turnN (hT : Valid a b n T) (hF : Flat a b n T) {x y z : ℤ} (h1 : InB a b n (x, y, z))
    (h2 : InB a b n (x + 1, y, z)) (e1 : T (x, y, z) = .N) (e2 : T (x + 1, y, z) = .N) :
    ∃ T', Valid a b n T' ∧ Flat a b n T' ∧ Reach a b n T T' ∧ cntN a b n T' = cntN a b n T - 2 ∧
      ∀ x' y' z', ¬ (x ≤ x' ∧ x' ≤ x + 1) → T' (x', y', z') = T (x', y', z') := by
  have a1 : ((x, y, z) : Cell) + Dir.E.vec = (x + 1, y, z) := by simp [Dir.vec]
  have a2 : ((x, y, z) : Cell) + Dir.N.vec = (x, y + 1, z) := by simp [Dir.vec]
  have a3 : ((x + 1, y, z) : Cell) + Dir.N.vec = (x + 1, y + 1, z) := by simp [Dir.vec]
  obtain ⟨hV, hR⟩ := flip_move (c := (x, y, z)) (d := .N) (e := .E) hT rfl h1 (by rw [a1]; exact h2)
    e1 (by rw [a1]; exact e2)
  obtain ⟨v1, v2, v3, v4, v5⟩ := flip_vals T (x, y, z) (d := .N) (e := .E) rfl
  rw [a2] at v2; rw [a1] at v3; rw [a1, a3] at v4; rw [a1, a2, a3] at v5
  have s1 := (rowN hT h1 e1).2
  have s2 := (rowN hT h2 e2).2
  refine ⟨_, hV, fun c hc => ?_, hR, ?_, fun x' y' z' h => v5 _ ?_ ?_ ?_ ?_⟩
  · by_cases k1 : c = (x, y, z)
    · subst k1; rw [v1]; simp
    by_cases k2 : c = (x, y + 1, z)
    · subst k2; rw [v2]; simp
    by_cases k3 : c = (x + 1, y, z)
    · subst k3; rw [v3]; simp [Dir.opp]
    by_cases k4 : c = (x + 1, y + 1, z)
    · subst k4; rw [v4]; simp [Dir.opp]
    rw [v5 c k1 k2 k3 k4]; exact hF c hc
  · have e : ∀ c, (if flipFn T (x, y, z) .N .E c = .N then (1 : ℤ) else 0) =
        (if T c = .N then 1 else 0) - (if c = (x, y, z) then 1 else 0) -
          (if c = (x + 1, y, z) then 1 else 0) := by
      intro c
      by_cases k1 : c = (x, y, z)
      · subst k1; rw [v1, e1]; simp
      by_cases k2 : c = (x, y + 1, z)
      · subst k2; rw [v2, s1]; simp
      by_cases k3 : c = (x + 1, y, z)
      · subst k3; rw [v3, e2]; simp [Dir.opp]
      by_cases k4 : c = (x + 1, y + 1, z)
      · subst k4; rw [v4, s2]; simp [Dir.opp]
      rw [v5 c k1 k2 k3 k4]; simp [k1, k3]
    unfold cntN
    rw [Finset.sum_congr rfl fun c _ => e c, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (mem_box.2 h1), if_pos (mem_box.2 h2)]
    ring
  all_goals (intro h'; simp only [Prod.mk.injEq] at h'; omega)

/-- two parallel `x`-dominoes are turned -/
lemma turnE (hT : Valid a b n T) (hF : Flat a b n T) {x y z : ℤ} (h1 : InB a b n (x, y, z))
    (h2 : InB a b n (x, y + 1, z)) (e1 : T (x, y, z) = .E) (e2 : T (x, y + 1, z) = .E) :
    ∃ T', Valid a b n T' ∧ Flat a b n T' ∧ Reach a b n T T' ∧ cntN a b n T' = cntN a b n T + 2 ∧
      T' (x, y, z) = .N ∧ T' (x + 1, y, z) = .N ∧
      ∀ x' y' z', ¬ (x ≤ x' ∧ x' ≤ x + 1) → T' (x', y', z') = T (x', y', z') := by
  have a1 : ((x, y, z) : Cell) + Dir.E.vec = (x + 1, y, z) := by simp [Dir.vec]
  have a2 : ((x, y, z) : Cell) + Dir.N.vec = (x, y + 1, z) := by simp [Dir.vec]
  have a3 : ((x, y + 1, z) : Cell) + Dir.E.vec = (x + 1, y + 1, z) := by simp [Dir.vec]
  obtain ⟨hV, hR⟩ := flip_move (c := (x, y, z)) (d := .E) (e := .N) hT rfl h1 (by rw [a2]; exact h2)
    e1 (by rw [a2]; exact e2)
  obtain ⟨v1, v2, v3, v4, v5⟩ := flip_vals T (x, y, z) (d := .E) (e := .N) rfl
  rw [a1] at v2; rw [a2] at v3; rw [a2, a3] at v4; rw [a1, a2, a3] at v5
  obtain ⟨i1, s1⟩ := rowE hT h1 e1
  obtain ⟨-, s2⟩ := rowE hT h2 e2
  refine ⟨_, hV, fun c hc => ?_, hR, ?_, v1, v2, fun x' y' z' h => v5 _ ?_ ?_ ?_ ?_⟩
  · by_cases k1 : c = (x, y, z)
    · subst k1; rw [v1]; simp
    by_cases k2 : c = (x + 1, y, z)
    · subst k2; rw [v2]; simp
    by_cases k3 : c = (x, y + 1, z)
    · subst k3; rw [v3]; simp [Dir.opp]
    by_cases k4 : c = (x + 1, y + 1, z)
    · subst k4; rw [v4]; simp [Dir.opp]
    rw [v5 c k1 k2 k3 k4]; exact hF c hc
  · have e : ∀ c, (if flipFn T (x, y, z) .E .N c = .N then (1 : ℤ) else 0) =
        (if T c = .N then 1 else 0) + (if c = (x, y, z) then 1 else 0) +
          (if c = (x + 1, y, z) then 1 else 0) := by
      intro c
      by_cases k1 : c = (x, y, z)
      · subst k1; rw [v1, e1]; simp
      by_cases k2 : c = (x + 1, y, z)
      · subst k2; rw [v2, s1]; simp
      by_cases k3 : c = (x, y + 1, z)
      · subst k3; rw [v3, e2]; simp [Dir.opp]
      by_cases k4 : c = (x + 1, y + 1, z)
      · subst k4; rw [v4, s2]; simp [Dir.opp]
      rw [v5 c k1 k2 k3 k4]; simp [k1, k2]
    unfold cntN
    rw [Finset.sum_congr rfl fun c _ => e c, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (mem_box.2 h1), if_pos (mem_box.2 i1)]
    ring
  all_goals (intro h'; simp only [Prod.mk.injEq] at h'; omega)

/-- Two `y`-dominoes with only `x`-dominoes between them can be brought together and turned. -/
lemma collapse : ∀ (g : ℕ) (T : Cell → Dir) (x1 x2 y z : ℤ), Valid a b n T → Flat a b n T →
    x2 - x1 = g + 1 → InB a b n (x1, y, z) → InB a b n (x2, y, z) →
    T (x1, y, z) = .N → T (x2, y, z) = .N →
    (∀ x, x1 < x → x < x2 → (T (x, y, z) = .E ∨ T (x, y, z) = .W) ∧
      (T (x, y + 1, z) = .E ∨ T (x, y + 1, z) = .W)) →
    ∃ T', Valid a b n T' ∧ Flat a b n T' ∧ Reach a b n T T' ∧ cntN a b n T' = cntN a b n T - 2
  | 0, T, x1, x2, y, z, hT, hF, hg, i1, i2, e1, e2, _ => by
    have : x2 = x1 + 1 := by push_cast at hg; omega
    subst this
    obtain ⟨T', h1, h2, h3, h4, -⟩ := turnN hT hF i1 i2 e1 e2
    exact ⟨T', h1, h2, h3, h4⟩
  | g + 1, T, x1, x2, y, z, hT, hF, hg, i1, i2, e1, e2, hb => by
    push_cast at hg
    obtain ⟨j1, s1⟩ := rowN hT i1 e1
    obtain ⟨j2, s2⟩ := rowN hT i2 e2
    have k1 : InB a b n (x1 + 1, y, z) := by simp only [InB] at *; omega
    have k2 : InB a b n (x1 + 1, y + 1, z) := by simp only [InB] at *; omega
    -- both rows continue with an `x`-domino
    have f1 : T (x1 + 1, y, z) = .E := by
      rcases (hb (x1 + 1) (by omega) (by omega)).1 with h | h
      · exact h
      · have := (rowW hT k1 h).2; rw [add_sub_cancel_right, e1] at this; simp at this
    have f2 : T (x1 + 1, y + 1, z) = .E := by
      rcases (hb (x1 + 1) (by omega) (by omega)).2 with h | h
      · exact h
      · have := (rowW hT k2 h).2; rw [add_sub_cancel_right, s1] at this; simp at this
    obtain ⟨m1, f3⟩ := rowE hT k1 f1
    have hg2 : x1 + 2 < x2 := by
      have h1 : x1 + 2 ≤ x2 := by omega
      rcases h1.lt_or_eq with h | h
      · exact h
      · have : x1 + 1 + 1 = x2 := by omega
        rw [this, e2] at f3; simp at f3
    obtain ⟨T1, V1, F1, R1, C1, n1, n2, o1⟩ := turnE hT hF k1 k2 f1 f2
    obtain ⟨T2, V2, F2, R2, C2, o2⟩ := turnN V1 F1 i1 k1 (by rw [o1 _ _ _ (by omega)]; exact e1) n1
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    have same : ∀ x' y' z', x1 + 2 < x' → T2 (x', y', z') = T (x', y', z') := by
      intro x' y' z' h
      rw [o2 _ _ _ (by omega), o1 _ _ _ (by omega)]
    have e12 : x1 + 1 + 1 = x1 + 2 := by ring
    rw [e12] at m1 n2
    obtain ⟨T3, V3, F3, R3, C3⟩ := collapse g' T2 (x1 + 2) x2 y z V2 F2 (by push_cast at hg; omega)
      m1 i2 (by rw [o2 _ _ _ (by omega)]; exact n2) (by rw [same _ _ _ hg2]; exact e2) (by
        intro x h1 h2
        rw [same _ _ _ h1, same _ _ _ h1]
        exact hb x (by omega) h2)
    exact ⟨T3, V3, F3, (R1.trans R2).trans R3, by rw [C3, C2, C1]; ring⟩

/-- If two `y`-dominoes in one row have only `x`-dominoes between them in the upper row and no
further `y`-domino of the same row, then some pair can be collapsed. -/
lemma nested (hT : Valid a b n T) (hF : Flat a b n T) : ∀ (g : ℕ) (x1 x2 y z : ℤ),
    (x2 - x1).toNat = g → x1 < x2 → InB a b n (x1, y, z) → InB a b n (x2, y, z) →
    T (x1, y, z) = .N → T (x2, y, z) = .N →
    (∀ x, x1 < x → x < x2 → T (x, y, z) ≠ .N ∧ T (x, y + 1, z) ≠ .N ∧ T (x, y + 1, z) ≠ .S) →
    ∃ T', Valid a b n T' ∧ Flat a b n T' ∧ Reach a b n T T' ∧ cntN a b n T' = cntN a b n T - 2 := by
  intro g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
    intro x1 x2 y z hg hlt i1 i2 e1 e2 hb
    obtain ⟨j1, s1⟩ := rowN hT i1 e1
    obtain ⟨j2, s2⟩ := rowN hT i2 e2
    have inb : ∀ x, x1 < x → x < x2 → InB a b n (x, y, z) ∧ InB a b n (x, y + 1, z) := by
      intro x h1 h2; simp only [InB] at *; omega
    have up : ∀ x, x1 < x → x < x2 → T (x, y + 1, z) = .E ∨ T (x, y + 1, z) = .W := by
      intro x h1 h2
      have hh := hF _ (inb x h1 h2).2
      have hh' := hb x h1 h2
      revert hh hh'; cases T (x, y + 1, z) <;> simp
    by_cases hs : ∃ x, x1 < x ∧ x < x2 ∧ T (x, y, z) = .S
    · have par := seg_even (fun x => T (x, y + 1, z)) (x2 - x1 - 1).toNat x1 x2 (by omega) (by
        intro x h1 h2
        rcases up x h1 h2 with h | h
        · obtain ⟨-, h3⟩ := rowE hT (inb x h1 h2).2 h
          refine Or.inl ⟨h, ?_, h3⟩
          by_contra h4
          have : x + 1 = x2 := by omega
          rw [this, s2] at h3; simp at h3
        · obtain ⟨-, h3⟩ := rowW hT (inb x h1 h2).2 h
          refine Or.inr ⟨h, ?_, h3⟩
          by_contra h4
          have : x - 1 = x1 := by omega
          rw [this, s1] at h3; simp at h3)
      obtain ⟨u1, u2, h1, h2, h3, h4, h5, h6⟩ := seg_pair (fun x => T (x, y, z)) x1 x2 (by omega) (by
        intro x h1 h2
        have hh := hF _ (inb x h1 h2).1
        have hh' := (hb x h1 h2).1
        have : T (x, y, z) = .E ∨ T (x, y, z) = .W ∨ T (x, y, z) = .S := by
          revert hh hh'; cases T (x, y, z) <;> simp
        rcases this with h | h | h
        · obtain ⟨-, h3⟩ := rowE hT (inb x h1 h2).1 h
          refine Or.inl ⟨h, ?_, h3⟩
          by_contra h4
          have : x + 1 = x2 := by omega
          rw [this, e2] at h3; simp at h3
        · obtain ⟨-, h3⟩ := rowW hT (inb x h1 h2).1 h
          refine Or.inr (Or.inl ⟨h, ?_, h3⟩)
          by_contra h4
          have : x - 1 = x1 := by omega
          rw [this, e1] at h3; simp at h3
        · exact Or.inr (Or.inr h)) hs
      try simp only at h4 h5 h6
      obtain ⟨m1, t1⟩ := rowS hT (inb u1 h1 (by omega)).1 h4
      obtain ⟨m2, t2⟩ := rowS hT (inb u2 (by omega) h3).1 h5
      refine ih (u2 - u1).toNat (by omega) u1 u2 (y - 1) z rfl h2 m1 m2 t1 t2 ?_
      intro x h7 h8
      have i := (inb x (by omega) (by omega)).1
      rw [sub_add_cancel]
      refine ⟨fun h => ?_, (hb x (by omega) (by omega)).1, h6 x h7 h8⟩
      have i' : InB a b n (x, y - 1, z) := by simp only [InB] at *; omega
      have := (rowN hT i' h).2
      rw [sub_add_cancel] at this
      exact h6 x h7 h8 this
    · refine collapse (x2 - x1 - 1).toNat T x1 x2 y z hT hF (by omega) i1 i2 e1 e2 ?_
      intro x h1 h2
      refine ⟨?_, up x h1 h2⟩
      have hh := hF _ (inb x h1 h2).1
      have hh' := (hb x h1 h2).1
      have hh'' : T (x, y, z) ≠ .S := fun h => hs ⟨x, h1, h2, h⟩
      revert hh hh' hh''; cases T (x, y, z) <;> simp

/-- a tiling without vertical dominoes that has a `y`-domino can lose two of them -/
lemma fewer (hae : Even a) (hT : Valid a b n T) (hF : Flat a b n T)
    (h : ∃ c, InB a b n c ∧ T c = .N) :
    ∃ T', Valid a b n T' ∧ Flat a b n T' ∧ Reach a b n T T' ∧ cntN a b n T' = cntN a b n T - 2 := by
  classical
  obtain ⟨⟨x0, y0, z⟩, i0, e0⟩ := h
  -- the last row of this floor with an `N`
  have hex : ∃ k : ℕ, ∃ x, InB a b n (x, (b : ℤ) - k, z) ∧ T (x, (b : ℤ) - k, z) = .N := by
    refine ⟨((b : ℤ) - y0).toNat, x0, ?_⟩
    have : (b : ℤ) - ((b : ℤ) - y0).toNat = y0 := by simp only [InB] at i0; omega
    rw [this]; exact ⟨i0, e0⟩
  obtain ⟨x, i1, e1⟩ := Nat.find_spec hex
  have hmin : ∀ x' y', (b : ℤ) - Nat.find hex < y' → InB a b n (x', y', z) → T (x', y', z) ≠ .N := by
    intro x' y' h1 h2 h3
    refine Nat.find_min hex (m := ((b : ℤ) - y').toNat) (by simp only [InB] at h2; omega) ⟨x', ?_⟩
    have : (b : ℤ) - ((b : ℤ) - y').toNat = y' := by simp only [InB] at h2; omega
    rw [this]; exact ⟨h2, h3⟩
  generalize (b : ℤ) - Nat.find hex = y at *
  obtain ⟨j1, s1⟩ := rowN hT i1 e1
  have inb : ∀ x : ℤ, -1 < x → x < a → InB a b n (x, y + 1, z) := by
    intro x h1 h2; simp only [InB] at *; omega
  obtain ⟨m, hm⟩ := hae
  obtain ⟨u1, u2, h1, h2, h3, h4, h5, h6⟩ := seg_pair (fun x => T (x, y + 1, z)) (-1 : ℤ) (a : ℤ) (by omega) (by
    intro x h1 h2
    have i := inb x h1 h2
    have hh := hF _ i
    have hh' := hmin x (y + 1) (by omega) i
    have : T (x, y + 1, z) = .E ∨ T (x, y + 1, z) = .W ∨ T (x, y + 1, z) = .S := by
      revert hh hh'; cases T (x, y + 1, z) <;> simp
    rcases this with h | h | h
    · obtain ⟨h3, h4⟩ := rowE hT i h
      exact Or.inl ⟨h, by simp only [InB] at h3; omega, h4⟩
    · obtain ⟨h3, h4⟩ := rowW hT i h
      exact Or.inr (Or.inl ⟨h, by simp only [InB] at h3; omega, h4⟩)
    · exact Or.inr (Or.inr h)) ⟨x, by simp only [InB] at i1; omega, by simp only [InB] at i1; omega, s1⟩
  try simp only at h4 h5 h6
  obtain ⟨m1, t1⟩ := rowS hT (inb u1 h1 (by omega)) h4
  obtain ⟨m2, t2⟩ := rowS hT (inb u2 (by omega) h3) h5
  rw [add_sub_cancel_right] at m1 m2 t1 t2
  refine nested hT hF _ u1 u2 y z rfl h2 m1 m2 t1 t2 ?_
  intro x' h7 h8
  have i := inb x' (by omega) (by omega)
  refine ⟨fun h => ?_, hmin x' (y + 1) (by omega) i, h6 x' h7 h8⟩
  have i' : InB a b n (x', y, z) := by simp only [InB] at *; omega
  exact h6 x' h7 h8 (rowN hT i' h).2

/-- the tiling by dominoes in direction `x` -/
noncomputable def canon (a b n : ℤ) : Cell → Dir := by
  classical
  exact fun c => if InB a b n c ∧ c.1 % 2 = 1 then .W else .E

lemma eq_canon (hT : Valid a b n T) (hF : Flat a b n T) (h : ∀ c, InB a b n c → T c ≠ .N) :
    T = canon a b n := by
  have key : ∀ (k : ℕ) (y z : ℤ), InB a b n (k, y, z) →
      T (k, y, z) = if (k : ℤ) % 2 = 1 then .W else .E := by
    have ew : ∀ c, InB a b n c → T c = .E ∨ T c = .W := by
      rintro ⟨x, y, z⟩ hc
      have h1 := hF _ hc
      have h2 := h _ hc
      have h3 : T (x, y, z) ≠ .S := fun h' => by
        obtain ⟨i, e⟩ := rowS hT hc h'; exact h _ i e
      revert h1 h2 h3; cases T (x, y, z) <;> simp
    intro k
    induction k with
    | zero =>
      intro y z hc
      rcases ew _ hc with h1 | h1
      · rw [h1]; simp
      · have := (rowW hT hc h1).1; simp [InB] at this
    | succ k ih =>
      intro y z hc
      have hc' : InB a b n (k, y, z) := by simp only [InB] at *; push_cast at hc; omega
      have e := ih y z hc'
      push_cast at hc ⊢
      by_cases hk : (k : ℤ) % 2 = 1
      · rw [if_pos hk] at e
        rw [if_neg (by omega)]
        rcases ew _ hc with h1 | h1
        · exact h1
        · have := (rowW hT hc h1).2
          rw [add_sub_cancel_right, e] at this; simp at this
      · rw [if_neg hk] at e
        rw [if_pos (by omega)]
        exact (rowE hT hc' e).2
  funext c
  unfold canon
  by_cases hc : InB a b n c
  · obtain ⟨x, y, z⟩ := c
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hc.1.1
    have := key k y z hc
    simp only [hc, true_and]
    convert this
  · simp only [hc, false_and, if_false]; exact hT.out c hc

/-- Flips join every tiling without vertical dominoes to `canon`. -/
theorem planar (hae : Even a) : ∀ (k : ℕ) (T : Cell → Dir), Valid a b n T → Flat a b n T →
    (cntN a b n T).toNat = k → Reach a b n T (canon a b n) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro T hT hF hk
    have nonneg : ∀ T : Cell → Dir, 0 ≤ cntN a b n T := fun T =>
      Finset.sum_nonneg fun c _ => by split <;> simp
    by_cases h : ∃ c, InB a b n c ∧ T c = .N
    · obtain ⟨T', V, F, R, C⟩ := fewer hae hT hF h
      have h1 := nonneg T'
      exact R.trans (ih _ (by omega) T' V F rfl)
    · rw [eq_canon hT hF fun c hc e => h ⟨c, hc, e⟩]; exact Reach.refl _

end
end DominoBox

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

/-!
# A move turns a tiling into a tiling

This is not needed for the theorem. It shows that all sets on the way from one tiling to another
are tilings of the same region.
-/

namespace DominoBox

lemma replace {R : Finset Cell} {𝒯 old new : Finset (Finset Cell)} (h : IsTiling R 𝒯)
    (ho : old ⊆ 𝒯) (hd : ∀ D ∈ new, ∃ c, ∃ u ∈ units, D = {c, c + u})
    (hc : ∀ x, (∃ D ∈ new, x ∈ D) ↔ ∃ D ∈ old, x ∈ D)
    (hn : ∀ x, ∀ D ∈ new, ∀ D' ∈ new, x ∈ D → x ∈ D' → D = D') :
    IsTiling R ((𝒯 \ old) ∪ new) := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · intro D hD
    rcases Finset.mem_union.1 hD with hD | hD
    · exact h1 D (Finset.mem_sdiff.1 hD).1
    · refine ⟨fun x hx => ?_, hd D hD⟩
      obtain ⟨D', h3, h4⟩ := (hc x).1 ⟨D, hD, hx⟩
      exact (h1 D' (ho h3)).1 h4
  · intro x hx
    obtain ⟨D, ⟨hD, hxD⟩, hu⟩ := h2 x hx
    by_cases hold : D ∈ old
    · obtain ⟨D', h3, h4⟩ := (hc x).2 ⟨D, hold, hxD⟩
      refine ⟨D', ⟨Finset.mem_union_right _ h3, h4⟩, ?_⟩
      rintro E ⟨hE, hxE⟩
      rcases Finset.mem_union.1 hE with hE | hE
      · obtain ⟨h5, h6⟩ := Finset.mem_sdiff.1 hE
        exact absurd (hu E ⟨h5, hxE⟩ ▸ hold) h6
      · exact hn x E hE D' h3 hxE h4
    · refine ⟨D, ⟨Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hD, hold⟩), hxD⟩, ?_⟩
      rintro E ⟨hE, hxE⟩
      rcases Finset.mem_union.1 hE with hE | hE
      · exact hu E ⟨(Finset.mem_sdiff.1 hE).1, hxE⟩
      · obtain ⟨D', h3, h4⟩ := (hc x).1 ⟨E, hE, hxE⟩
        exact absurd (hu D' ⟨ho h3, h4⟩ ▸ h3) hold

lemma ring_or (p1 p2 p3 q1 q2 q3 : Prop) : ((p2 ∨ q1) ∨ (p3 ∨ q2) ∨ p1 ∨ q3) ↔
    ((p1 ∨ q1) ∨ (p2 ∨ q2) ∨ p3 ∨ q3) := by
  constructor <;> rintro ((h | h) | (h | h) | h | h) <;> simp [h]

lemma dir_perp {d e : Dir} (h : Perp d.vec e.vec) : d.perp e = true := by
  revert h; cases d <;> cases e <;> simp [Perp, Dir.vec, Dir.perp, Dir.opp]

theorem Move.isTiling {R : Finset Cell} {𝒯 𝒯' : Finset (Finset Cell)} (h : IsTiling R 𝒯)
    (hm : Move 𝒯 𝒯') : IsTiling R 𝒯' := by
  rcases hm with ⟨c, u, hu, v, hv, p, m1, m2, rfl⟩ |
    ⟨c, u, hu, v, hv, w, hw, p1, p2, p3, m1, m2, m3, rfl⟩
  · obtain ⟨d, rfl⟩ := exists_dir hu
    obtain ⟨e, rfl⟩ := exists_dir hv
    have a1 : d.vec ≠ 0 := vec_ne_zero d
    have a2 : d.vec ≠ e.vec := p.1
    have a3 : d.vec + e.vec ≠ 0 := fun h => p.2 (eq_neg_of_add_eq_zero_left h)
    refine replace h ?_ ?_ ?_ ?_
    · intro D hD
      simp only [Finset.mem_insert, Finset.mem_singleton] at hD
      rcases hD with rfl | rfl <;> assumption
    · intro D hD
      simp only [Finset.mem_insert, Finset.mem_singleton] at hD
      rcases hD with rfl | rfl
      exacts [⟨_, _, hv, rfl⟩, ⟨_, _, hv, rfl⟩]
    · intro x
      simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
      rw [add_right_comm c e.vec d.vec]
      exact or_or_or_comm
    · intro x D hD D' hD' hx hx'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hD hD'
      have dis : x ∈ ({c, c + e.vec} : Finset Cell) → x ∈ ({c + d.vec, c + d.vec + e.vec} : Finset Cell) →
          False := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (rfl | rfl) (h | h)
        · exact a1 (left_eq_add.1 h)
        · rw [add_assoc] at h; exact a3 (left_eq_add.1 h)
        · exact a2 (add_left_cancel h).symm
        · rw [add_right_comm] at h; exact a1 (left_eq_add.1 h)
      rcases hD with rfl | rfl <;> rcases hD' with rfl | rfl
      · rfl
      · exact (dis hx hx').elim
      · exact (dis hx' hx).elim
      · rfl
  · obtain ⟨d, rfl⟩ := exists_dir hu
    obtain ⟨e, rfl⟩ := exists_dir hv
    obtain ⟨f, rfl⟩ := exists_dir hw
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15⟩ :=
      trit_ne d e f (dir_perp p1) (dir_perp p2) (dir_perp p3)
    refine replace h ?_ ?_ ?_ ?_
    · intro D hD
      simp only [Finset.mem_insert, Finset.mem_singleton] at hD
      rcases hD with rfl | rfl | rfl <;> assumption
    · intro D hD
      simp only [Finset.mem_insert, Finset.mem_singleton] at hD
      rcases hD with rfl | rfl | rfl
      exacts [⟨_, _, hu, rfl⟩, ⟨_, _, hv, rfl⟩, ⟨_, _, hw, rfl⟩]
    · intro x
      simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
      rw [add_right_comm c e.vec d.vec, add_right_comm c f.vec e.vec, add_right_comm c d.vec f.vec]
      exact ring_or _ _ _ _ _ _
    · intro x D hD D' hD' hx hx'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hD hD'
      have g1 := add_comm e.vec d.vec
      have g2 := add_comm f.vec e.vec
      have g3 := add_comm d.vec f.vec
      have dis : ∀ y : Cell, ((y = e.vec ∨ y = e.vec + d.vec) → (y = f.vec ∨ y = f.vec + e.vec) → False) ∧
          ((y = e.vec ∨ y = e.vec + d.vec) → (y = d.vec ∨ y = d.vec + f.vec) → False) ∧
          ((y = f.vec ∨ y = f.vec + e.vec) → (y = d.vec ∨ y = d.vec + f.vec) → False) := by
        intro y
        rw [g1, g2, g3]
        refine ⟨?_, ?_, ?_⟩
        · rintro (rfl | rfl) (h | h)
          exacts [n3 h.symm, n8 h.symm, n6 h, n10 h.symm]
        · rintro (rfl | rfl) (h | h)
          exacts [n1 h, n12 h.symm, n4 h, n14 h.symm]
        · rintro (rfl | rfl) (h | h)
          exacts [n2 h, n13 h.symm, n7 h, n15 h.symm]
      obtain ⟨d1, d2, d3⟩ := dis (x - c)
      have mem : ∀ s t : Cell, x ∈ ({c + s, c + s + t} : Finset Cell) → (x - c = s ∨ x - c = s + t) := by
        intro s t hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · left; abel
        · right; abel
      rcases hD with rfl | rfl | rfl <;> rcases hD' with rfl | rfl | rfl
      · rfl
      · exact (d1 (mem _ _ hx) (mem _ _ hx')).elim
      · exact (d2 (mem _ _ hx) (mem _ _ hx')).elim
      · exact (d1 (mem _ _ hx') (mem _ _ hx)).elim
      · rfl
      · exact (d3 (mem _ _ hx) (mem _ _ hx')).elim
      · exact (d2 (mem _ _ hx') (mem _ _ hx)).elim
      · exact (d3 (mem _ _ hx') (mem _ _ hx)).elim
      · rfl

end DominoBox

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

/-! # Perfect matchings of the box graph are domino tilings -/

namespace DominoBox
open PhysicsCommons.PC004168

section bridge
variable {a b n : ℕ}

/-- the cell of a vertex -/
def vcell (p : Fin a × Fin b × Fin n) : Cell := (((p.1 : ℕ) : ℤ), ((p.2.1 : ℕ) : ℤ), ((p.2.2 : ℕ) : ℤ))

lemma vcell_inj : Function.Injective (vcell : Fin a × Fin b × Fin n → Cell) := by
  rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ h
  simp only [vcell, Prod.mk.injEq, Nat.cast_inj, Fin.val_inj] at h
  simp only [Prod.mk.injEq]; exact h

lemma vcell_mem (p : Fin a × Fin b × Fin n) : vcell p ∈ box a b n := by
  rw [mem_box]; simp only [InB, vcell]; omega

lemma exists_vcell {c : Cell} (h : c ∈ box a b n) : ∃ p : Fin a × Fin b × Fin n, vcell p = c := by
  obtain ⟨x, y, z⟩ := c
  rw [mem_box] at h
  simp only [InB] at h
  refine ⟨(⟨x.toNat, by omega⟩, ⟨y.toNat, by omega⟩, ⟨z.toNat, by omega⟩), ?_⟩
  simp only [vcell, Prod.mk.injEq]
  omega

lemma adj_iff (p q : Fin a × Fin b × Fin n) :
    (boxGraph a b n).Adj p q ↔ ∃ u ∈ units, vcell q = vcell p + u := by
  obtain ⟨x, y, z⟩ := p
  obtain ⟨x', y', z'⟩ := q
  simp only [boxGraph, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, vcell, units,
    Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, Prod.mk_add_mk,
    Prod.mk.injEq, Fin.ext_iff]
  constructor
  · rintro (⟨h | h, h1, h2⟩ | ⟨⟨h | h, h1⟩ | ⟨h | h, h1⟩, h2⟩)
    · left; omega
    · right; left; omega
    · right; right; left; omega
    · right; right; right; left; omega
    · right; right; right; right; left; omega
    · right; right; right; right; right; omega
  · rintro (h | h | h | h | h | h)
    · exact Or.inl ⟨Or.inl (by omega), by omega, by omega⟩
    · exact Or.inl ⟨Or.inr (by omega), by omega, by omega⟩
    · exact Or.inr ⟨Or.inl ⟨Or.inl (by omega), by omega⟩, by omega⟩
    · exact Or.inr ⟨Or.inl ⟨Or.inr (by omega), by omega⟩, by omega⟩
    · exact Or.inr ⟨Or.inr ⟨Or.inl (by omega), by omega⟩, by omega⟩
    · exact Or.inr ⟨Or.inr ⟨Or.inr (by omega), by omega⟩, by omega⟩

lemma pair_eq {p q r s : Fin a × Fin b × Fin n} :
    ({vcell p, vcell q} : Finset Cell) = {vcell r, vcell s} ↔ s(p, q) = s(r, s) := by
  rw [← Finset.coe_inj, Sym2.eq_iff]
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.pair_eq_pair_iff, vcell_inj.eq_iff]

open Classical in
/-- the domino tiling of a perfect matching -/
noncomputable def tl (M : PerfectMatching (boxGraph a b n)) : Finset (Finset Cell) :=
  (box a b n).powerset.filter fun D => ∃ p q, M.val.Adj p q ∧ D = {vcell p, vcell q}

lemma mem_tl {M : PerfectMatching (boxGraph a b n)} {D : Finset Cell} :
    D ∈ tl M ↔ ∃ p q, M.val.Adj p q ∧ D = {vcell p, vcell q} := by
  classical
  simp only [tl, Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
  rintro ⟨p, q, -, rfl⟩ x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> exact vcell_mem _

lemma pair_mem {M : PerfectMatching (boxGraph a b n)} {p q : Fin a × Fin b × Fin n} :
    ({vcell p, vcell q} : Finset Cell) ∈ tl M ↔ M.val.Adj p q := by
  rw [mem_tl]
  constructor
  · rintro ⟨r, s, h, e⟩
    rcases Sym2.eq_iff.1 (pair_eq.1 e) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [h, h.symm]
  · exact fun h => ⟨p, q, h, rfl⟩

lemma tl_tiling (M : PerfectMatching (boxGraph a b n)) : IsTiling (box a b n) (tl M) := by
  constructor
  · intro D hD
    obtain ⟨p, q, h, rfl⟩ := mem_tl.1 hD
    refine ⟨?_, vcell p, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact vcell_mem _
    · obtain ⟨u, hu, e⟩ := (adj_iff p q).1 h.adj_sub
      exact ⟨u, hu, by rw [e]⟩
  · intro c hc
    obtain ⟨p, rfl⟩ := exists_vcell hc
    obtain ⟨q, hq, hu⟩ := M.2.1 (M.2.2 p)
    refine ⟨{vcell p, vcell q}, ⟨pair_mem.2 hq, by simp⟩, ?_⟩
    rintro D ⟨hD, hp⟩
    obtain ⟨r, s, h, rfl⟩ := mem_tl.1 hD
    simp only [Finset.mem_insert, Finset.mem_singleton, vcell_inj.eq_iff] at hp
    rcases hp with rfl | rfl
    · rw [hu s h]
    · rw [hu r h.symm, Finset.pair_comm]

lemma tl_inj {M N : PerfectMatching (boxGraph a b n)} (h : tl M = tl N) : M = N := by
  apply Subtype.ext
  apply SimpleGraph.Subgraph.ext
  · rw [M.2.2.verts_eq_univ, N.2.2.verts_eq_univ]
  · funext p q
    rw [← pair_mem, ← pair_mem, h]

lemma tl_surj {𝒯 : Finset (Finset Cell)} (h : IsTiling (box a b n) 𝒯) :
    ∃ M : PerfectMatching (boxGraph a b n), tl M = 𝒯 := by
  obtain ⟨h1, h2⟩ := h
  have key : ∀ D ∈ 𝒯, ∃ p q : Fin a × Fin b × Fin n,
      (boxGraph a b n).Adj p q ∧ D = {vcell p, vcell q} := by
    intro D hD
    obtain ⟨hs, c, u, hu, rfl⟩ := h1 D hD
    obtain ⟨p, hp⟩ := exists_vcell (hs (Finset.mem_insert_self _ _))
    obtain ⟨q, hq⟩ := exists_vcell (hs (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    exact ⟨p, q, (adj_iff p q).2 ⟨u, hu, by rw [hp, hq]⟩, by rw [hp, hq]⟩
  let M : (boxGraph a b n).Subgraph :=
    { verts := Set.univ
      Adj := fun p q => (boxGraph a b n).Adj p q ∧ ({vcell p, vcell q} : Finset Cell) ∈ 𝒯
      adj_sub := fun h => h.1
      edge_vert := fun _ => Set.mem_univ _
      symm := by
        constructor; intro p q h; exact ⟨h.1.symm, by rw [Finset.pair_comm]; exact h.2⟩ }
  have hM : M.IsPerfectMatching := by
    refine ⟨fun p _ => ?_, fun p => Set.mem_univ p⟩
    obtain ⟨D, ⟨hD, hp⟩, hu⟩ := h2 (vcell p) (vcell_mem p)
    obtain ⟨r, s, hrs, rfl⟩ := key D hD
    have ex : ∃ q, (boxGraph a b n).Adj p q ∧ ({vcell p, vcell q} : Finset Cell) = {vcell r, vcell s} := by
      simp only [Finset.mem_insert, Finset.mem_singleton, vcell_inj.eq_iff] at hp
      rcases hp with rfl | rfl
      exacts [⟨s, hrs, rfl⟩, ⟨r, hrs.symm, Finset.pair_comm _ _⟩]
    obtain ⟨q, hq, e⟩ := ex
    refine ⟨q, ⟨hq, by rw [e]; exact hD⟩, ?_⟩
    rintro q' ⟨hq', hD'⟩
    have e' := hu _ ⟨hD', by simp⟩
    rw [← e, pair_eq] at e'
    exact Sym2.congr_right.1 e'
  refine ⟨⟨M, hM⟩, ?_⟩
  ext D
  rw [mem_tl]
  constructor
  · rintro ⟨p, q, h, rfl⟩; exact h.2
  · intro hD
    obtain ⟨p, q, h, rfl⟩ := key D hD
    exact ⟨p, q, ⟨h, hD⟩, rfl⟩

/-- a domino that shares a cell with another domino of the tiling is not in the tiling -/
lemma not_mem_of {R : Finset Cell} {𝒯 : Finset (Finset Cell)} (h : IsTiling R 𝒯)
    {D D' : Finset Cell} {x : Cell} (hD' : D' ∈ 𝒯) (hx : x ∈ D) (hx' : x ∈ D') (hne : D ≠ D') :
    D ∉ 𝒯 := fun hD =>
  hne ((h.2 x ((h.1 D' hD').1 hx')).unique ⟨hD, hx⟩ ⟨hD', hx'⟩)

lemma sd_aux (T O N : Prop) (h1 : O → T) (h2 : N → ¬T) :
    (T ∧ ¬((T ∧ ¬O) ∨ N) ∨ ((T ∧ ¬O) ∨ N) ∧ ¬T) ↔ O ∨ N := by
  by_cases T <;> by_cases O <;> by_cases N <;> simp_all

lemma or4 (p q r s : Prop) : ((p ∨ q) ∨ r ∨ s) ↔ (p ∨ s ∨ q ∨ r) := by
  constructor <;> rintro (h | h) <;> (try rcases h with h | h) <;> (try rcases h with h | h) <;>
    simp [h]

lemma or6 (p1 p2 p3 q1 q2 q3 : Prop) :
    ((p1 ∨ p2 ∨ p3) ∨ q1 ∨ q2 ∨ q3) ↔ (p1 ∨ q1 ∨ p2 ∨ q2 ∨ p3 ∨ q3) := by
  constructor
  · rintro ((h | h | h) | h | h | h) <;> simp [h]
  · rintro (h | h | h | h | h | h) <;> simp [h]

lemma cycle4 {V : Type*} {G : SimpleGraph V} {q1 q2 q3 q4 : V} (h : [q1, q2, q3, q4].Nodup)
    (g1 : G.Adj q1 q2) (g2 : G.Adj q2 q3) (g3 : G.Adj q3 q4) (g4 : G.Adj q4 q1) :
    (SimpleGraph.Walk.cons g1 (.cons g2 (.cons g3 (.cons g4 .nil)))).IsCycle := by
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
    and_true, List.nodup_nil] at h
  obtain ⟨⟨r12, r13, r14⟩, ⟨r23, r24⟩, r34⟩ := h
  rw [SimpleGraph.Walk.cons_isCycle_iff]
  simp [r12, r13, r14, r23, r24, r34, Ne.symm r12, Ne.symm r13, Ne.symm r14]

lemma cycle6 {V : Type*} {G : SimpleGraph V} {q1 q2 q3 q4 q5 q6 : V}
    (h : [q1, q2, q3, q4, q5, q6].Nodup)
    (g1 : G.Adj q1 q2) (g2 : G.Adj q2 q3) (g3 : G.Adj q3 q4) (g4 : G.Adj q4 q5)
    (g5 : G.Adj q5 q6) (g6 : G.Adj q6 q1) :
    (SimpleGraph.Walk.cons g1 (.cons g2 (.cons g3 (.cons g4 (.cons g5 (.cons g6
      .nil)))))).IsCycle := by
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
    and_true, List.nodup_nil] at h
  obtain ⟨⟨r12, r13, r14, r15, r16⟩, ⟨r23, r24, r25, r26⟩, ⟨r34, r35, r36⟩, ⟨r45, r46⟩, r56⟩ := h
  rw [SimpleGraph.Walk.cons_isCycle_iff]
  simp [r12, r13, r14, r15, r16, r23, r24, r25, r26, r34, r35, r36, r45, r46, r56, Ne.symm r12,
    Ne.symm r13, Ne.symm r14, Ne.symm r15, Ne.symm r16]

lemma edge_diff {M N : PerfectMatching (boxGraph a b n)} {old new : Finset (Finset Cell)}
    (ho : ∀ D ∈ old, D ∈ tl M) (hn : ∀ D ∈ new, D ∉ tl M) (e : tl N = (tl M \ old) ∪ new)
    (p q : Fin a × Fin b × Fin n) : s(p, q) ∈ symmDiff M.val.edgeSet N.val.edgeSet ↔
      ({vcell p, vcell q} : Finset Cell) ∈ old ∨ ({vcell p, vcell q} : Finset Cell) ∈ new := by
  rw [Set.mem_symmDiff, SimpleGraph.Subgraph.mem_edgeSet, SimpleGraph.Subgraph.mem_edgeSet,
    ← pair_mem, ← pair_mem, e, Finset.mem_union, Finset.mem_sdiff]
  exact sd_aux _ _ _ (ho _) (hn _)

lemma flip_adj {M N : PerfectMatching (boxGraph a b n)} {q1 q2 q3 q4 : Fin a × Fin b × Fin n}
    (h : [q1, q2, q3, q4].Nodup) (g1 : (boxGraph a b n).Adj q1 q2) (g2 : (boxGraph a b n).Adj q3 q2)
    (g3 : (boxGraph a b n).Adj q3 q4) (g4 : (boxGraph a b n).Adj q1 q4)
    (m1 : {vcell q1, vcell q2} ∈ tl M) (m2 : {vcell q3, vcell q4} ∈ tl M)
    (e : tl N = (tl M \ {{vcell q1, vcell q2}, {vcell q3, vcell q4}}) ∪
      {{vcell q1, vcell q4}, {vcell q3, vcell q2}}) : (moveGraph a b n).Adj M N := by
  have hc := cycle4 h g1 g2.symm g3 g4.symm
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
    and_true, List.nodup_nil] at h
  obtain ⟨⟨r12, r13, r14⟩, ⟨r23, r24⟩, r34⟩ := h
  have hT := tl_tiling M
  have hn : ∀ D ∈ ({{vcell q1, vcell q4}, {vcell q3, vcell q2}} : Finset (Finset Cell)),
      D ∉ tl M := by
    intro D hD
    simp only [Finset.mem_insert, Finset.mem_singleton] at hD
    rcases hD with rfl | rfl
    · exact not_mem_of hT m1 (x := vcell q1) (by simp) (by simp)
        (by rw [Ne, pair_eq, Sym2.congr_right]; exact Ne.symm r24)
    · exact not_mem_of hT m2 (x := vcell q3) (by simp) (by simp)
        (by rw [Ne, pair_eq, Sym2.congr_right]; exact r24)
  have ho : ∀ D ∈ ({{vcell q1, vcell q2}, {vcell q3, vcell q4}} : Finset (Finset Cell)),
      D ∈ tl M := by
    intro D hD
    simp only [Finset.mem_insert, Finset.mem_singleton] at hD
    rcases hD with rfl | rfl <;> assumption
  refine ⟨q1, _, hc, Or.inl rfl, ?_⟩
  ext x
  induction x using Sym2.ind with
  | _ x y =>
    rw [edge_diff ho hn e]
    simp only [Finset.mem_insert, Finset.mem_singleton, pair_eq, SimpleGraph.Walk.mem_edgeSet,
      SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons, List.not_mem_nil,
      or_false, Sym2.eq_swap (a := q2) (b := q3), Sym2.eq_swap (a := q4) (b := q1)]
    exact or4 _ _ _ _

lemma trit_adj {M N : PerfectMatching (boxGraph a b n)}
    {q1 q2 q3 q4 q5 q6 : Fin a × Fin b × Fin n} (h : [q1, q2, q3, q4, q5, q6].Nodup)
    (g1 : (boxGraph a b n).Adj q1 q2) (g2 : (boxGraph a b n).Adj q3 q2)
    (g3 : (boxGraph a b n).Adj q3 q4) (g4 : (boxGraph a b n).Adj q5 q4)
    (g5 : (boxGraph a b n).Adj q5 q6) (g6 : (boxGraph a b n).Adj q1 q6)
    (m1 : {vcell q1, vcell q2} ∈ tl M) (m2 : {vcell q3, vcell q4} ∈ tl M)
    (m3 : {vcell q5, vcell q6} ∈ tl M)
    (e : tl N = (tl M \ {{vcell q1, vcell q2}, {vcell q3, vcell q4}, {vcell q5, vcell q6}}) ∪
      {{vcell q3, vcell q2}, {vcell q5, vcell q4}, {vcell q1, vcell q6}}) :
    (moveGraph a b n).Adj M N := by
  have hc := cycle6 h g1 g2.symm g3 g4.symm g5 g6.symm
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
    and_true, List.nodup_nil] at h
  obtain ⟨⟨r12, r13, r14, r15, r16⟩, ⟨r23, r24, r25, r26⟩, ⟨r34, r35, r36⟩, ⟨r45, r46⟩, r56⟩ := h
  have hT := tl_tiling M
  have hn : ∀ D ∈ ({{vcell q3, vcell q2}, {vcell q5, vcell q4}, {vcell q1, vcell q6}} :
      Finset (Finset Cell)), D ∉ tl M := by
    intro D hD
    simp only [Finset.mem_insert, Finset.mem_singleton] at hD
    rcases hD with rfl | rfl | rfl
    · exact not_mem_of hT m2 (x := vcell q3) (by simp) (by simp)
        (by rw [Ne, pair_eq, Sym2.congr_right]; exact r24)
    · exact not_mem_of hT m3 (x := vcell q5) (by simp) (by simp)
        (by rw [Ne, pair_eq, Sym2.congr_right]; exact r46)
    · exact not_mem_of hT m1 (x := vcell q1) (by simp) (by simp)
        (by rw [Ne, pair_eq, Sym2.congr_right]; exact Ne.symm r26)
  have ho : ∀ D ∈ ({{vcell q1, vcell q2}, {vcell q3, vcell q4}, {vcell q5, vcell q6}} :
      Finset (Finset Cell)), D ∈ tl M := by
    intro D hD
    simp only [Finset.mem_insert, Finset.mem_singleton] at hD
    rcases hD with rfl | rfl | rfl <;> assumption
  refine ⟨q1, _, hc, Or.inr rfl, ?_⟩
  ext x
  induction x using Sym2.ind with
  | _ x y =>
    rw [edge_diff ho hn e]
    simp only [Finset.mem_insert, Finset.mem_singleton, pair_eq, SimpleGraph.Walk.mem_edgeSet,
      SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons, List.not_mem_nil,
      or_false, Sym2.eq_swap (a := q2) (b := q3), Sym2.eq_swap (a := q4) (b := q5),
      Sym2.eq_swap (a := q6) (b := q1)]
    exact or6 _ _ _ _ _ _

lemma ne_of {c : Cell} {p q : Fin a × Fin b × Fin n} {s t : Cell} (hp : vcell p = c + s)
    (hq : vcell q = c + t) (hst : s ≠ t) : p ≠ q := by
  rintro rfl; exact hst (add_left_cancel (hp.symm.trans hq))

/-- a move of tilings is an edge of the move graph -/
lemma move_adj {M N : PerfectMatching (boxGraph a b n)} (h : Move (tl M) (tl N)) :
    (moveGraph a b n).Adj M N := by
  have hT := tl_tiling M
  have inb : ∀ {x y : Cell}, ({x, y} : Finset Cell) ∈ tl M →
      (∃ p : Fin a × Fin b × Fin n, vcell p = x) ∧ ∃ q : Fin a × Fin b × Fin n, vcell q = y :=
    fun h => ⟨exists_vcell ((hT.1 _ h).1 (by simp)), exists_vcell ((hT.1 _ h).1 (by simp))⟩
  rcases h with ⟨c, u, hu, v, hv, p, m1, m2, e⟩ |
    ⟨c, u, hu, v, hv, w, hw, p1, p2, p3, m1, m2, m3, e⟩
  · obtain ⟨d, rfl⟩ := exists_dir hu
    obtain ⟨f, rfl⟩ := exists_dir hv
    have a1 : d.vec ≠ 0 := vec_ne_zero d
    have a2 : f.vec ≠ 0 := vec_ne_zero f
    have a4 : f.vec + d.vec ≠ 0 := fun h => p.2 (eq_neg_of_add_eq_zero_right h)
    rw [add_right_comm c d.vec f.vec, Finset.pair_comm (c + d.vec)] at e
    rw [Finset.pair_comm (c + f.vec)] at m2 e
    obtain ⟨⟨q1, h1⟩, q2, h2⟩ := inb m1
    obtain ⟨⟨q3, h3⟩, q4, h4⟩ := inb m2
    have h1' : vcell q1 = c + 0 := by rw [h1, add_zero]
    have h3' : vcell q3 = c + (f.vec + d.vec) := by rw [h3, add_assoc]
    have g1 : (boxGraph a b n).Adj q1 q2 := (adj_iff _ _).2 ⟨_, hu, by rw [h1, h2]⟩
    have g2 : (boxGraph a b n).Adj q2 q3 :=
      (adj_iff _ _).2 ⟨_, hv, by rw [h2, h3, add_right_comm]⟩
    have g3 : (boxGraph a b n).Adj q4 q3 := (adj_iff _ _).2 ⟨_, hu, by rw [h4, h3]⟩
    have g4 : (boxGraph a b n).Adj q1 q4 := (adj_iff _ _).2 ⟨_, hv, by rw [h1, h4]⟩
    rw [← h2, ← h1] at m1
    rw [← h3, ← h4] at m2
    rw [← h3, ← h4, ← h2, ← h1] at e
    refine flip_adj ?_ g1 g2.symm g3.symm g4 m1 m2 e
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
      and_true, List.nodup_nil]
    exact ⟨⟨ne_of h1' h2 a1.symm, ne_of h1' h3' a4.symm, ne_of h1' h4 a2.symm⟩,
      ⟨ne_of h2 h3' (fun h => a2 (right_eq_add.1 h)), ne_of h2 h4 p.1⟩,
      ne_of h3' h4 (fun h => a1 (add_eq_left.1 h))⟩
  · obtain ⟨d, rfl⟩ := exists_dir hu
    obtain ⟨f, rfl⟩ := exists_dir hv
    obtain ⟨g, rfl⟩ := exists_dir hw
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15⟩ :=
      trit_ne d f g (dir_perp p1) (dir_perp p2) (dir_perp p3)
    rw [add_right_comm c f.vec d.vec, add_right_comm c g.vec f.vec,
      add_right_comm c d.vec g.vec] at e
    obtain ⟨⟨q1, h1⟩, q2, h2⟩ := inb m1
    obtain ⟨⟨q3, h3⟩, q4, h4⟩ := inb m2
    obtain ⟨⟨q5, h5⟩, q6, h6⟩ := inb m3
    have h2' : vcell q2 = c + (d.vec + f.vec) := by rw [h2, add_assoc]
    have h4' : vcell q4 = c + (f.vec + g.vec) := by rw [h4, add_assoc]
    have h6' : vcell q6 = c + (g.vec + d.vec) := by rw [h6, add_assoc]
    have g1 : (boxGraph a b n).Adj q1 q2 := (adj_iff _ _).2 ⟨_, hv, by rw [h1, h2]⟩
    have g2 : (boxGraph a b n).Adj q3 q2 :=
      (adj_iff _ _).2 ⟨_, hu, by rw [h3, h2, add_right_comm]⟩
    have g3 : (boxGraph a b n).Adj q3 q4 := (adj_iff _ _).2 ⟨_, hw, by rw [h3, h4]⟩
    have g4 : (boxGraph a b n).Adj q5 q4 :=
      (adj_iff _ _).2 ⟨_, hv, by rw [h5, h4, add_right_comm]⟩
    have g5 : (boxGraph a b n).Adj q5 q6 := (adj_iff _ _).2 ⟨_, hu, by rw [h5, h6]⟩
    have g6 : (boxGraph a b n).Adj q1 q6 :=
      (adj_iff _ _).2 ⟨_, hw, by rw [h1, h6, add_right_comm]⟩
    rw [← h2, ← h1] at m1
    rw [← h4, ← h3] at m2
    rw [← h6, ← h5] at m3
    rw [← h2, ← h4, ← h6, ← h1, ← h3, ← h5] at e
    refine trit_adj ?_ g1 g2 g3 g4 g5 g6 m1 m2 m3 e
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
      and_true, List.nodup_nil]
    exact ⟨⟨ne_of h1 h2' n4.symm, ne_of h1 h3 n1.symm, ne_of h1 h4' n7.symm, ne_of h1 h5 n2.symm,
      ne_of h1 h6' n11.symm⟩, ⟨ne_of h2' h3 n5, ne_of h2' h4' n10.symm, ne_of h2' h5 n6,
      ne_of h2' h6' n14.symm⟩, ⟨ne_of h3 h4' n8.symm, ne_of h3 h5 n3.symm, ne_of h3 h6' n12.symm⟩,
      ⟨ne_of h4' h5 n9, ne_of h4' h6' n15.symm⟩, ne_of h5 h6' n13.symm⟩

theorem reach_of_joined {M : PerfectMatching (boxGraph a b n)} {𝒯 : Finset (Finset Cell)}
    (h : Joined (tl M) 𝒯) : ∃ N, tl N = 𝒯 ∧ (moveGraph a b n).Reachable M N := by
  induction h with
  | refl => exact ⟨M, rfl, .refl _⟩
  | tail _ hm ih =>
    obtain ⟨K, rfl, hK⟩ := ih
    obtain ⟨N, rfl⟩ := tl_surj (Move.isTiling (tl_tiling K) hm)
    exact ⟨N, rfl, hK.trans (move_adj hm).reachable⟩

/-- a fixed-point free pairing of neighbours is a perfect matching -/
lemma matching_of (σ : Fin a × Fin b × Fin n → Fin a × Fin b × Fin n) (h2 : ∀ p, σ (σ p) = p)
    (h : ∀ p, (boxGraph a b n).Adj p (σ p)) : Nonempty (PerfectMatching (boxGraph a b n)) := by
  let M : (boxGraph a b n).Subgraph :=
    { verts := Set.univ
      Adj := fun p q => q = σ p
      adj_sub := by rintro p q rfl; exact h p
      edge_vert := fun _ => Set.mem_univ _
      symm := by
        constructor; rintro p q rfl; exact (h2 p).symm }
  exact ⟨⟨M, fun p _ => ⟨σ p, rfl, fun _ h => h⟩, fun p => Set.mem_univ p⟩⟩

/-- the partner of `k` in the pairing 0-1, 2-3, … -/
def mate {m : ℕ} (hm : Even m) (k : Fin m) : Fin m :=
  ⟨if (k : ℕ) % 2 = 0 then k + 1 else k - 1, by
    have := k.2; obtain ⟨r, rfl⟩ := hm; split <;> omega⟩

lemma mate_mate {m : ℕ} (hm : Even m) (k : Fin m) : mate hm (mate hm k) = k := by
  apply Fin.ext; simp only [mate]; split <;> split <;> omega

lemma mate_adj {m : ℕ} (hm : Even m) (k : Fin m) : (SimpleGraph.pathGraph m).Adj k (mate hm k) := by
  rw [SimpleGraph.pathGraph_adj]; simp only [mate]; split <;> omega

lemma exists_matching (hV : Even (a * b * n)) : Nonempty (PerfectMatching (boxGraph a b n)) := by
  rcases Nat.even_mul.1 hV with hV | hn
  · rcases Nat.even_mul.1 hV with ha | hb
    · exact matching_of (fun p => (mate ha p.1, p.2)) (fun p => by simp [mate_mate])
        (fun p => by simp [boxGraph, SimpleGraph.boxProd_adj, mate_adj])
    · exact matching_of (fun p => (p.1, mate hb p.2.1, p.2.2)) (fun p => by simp [mate_mate])
        (fun p => by simp [boxGraph, SimpleGraph.boxProd_adj, mate_adj])
  · exact matching_of (fun p => (p.1, p.2.1, mate hn p.2.2)) (fun p => by simp [mate_mate])
      (fun p => by simp [boxGraph, SimpleGraph.boxProd_adj, mate_adj])

end bridge
end DominoBox

end

/-- Every three-dimensional box of even volume and side lengths at least two has
a connected dimer move graph using alternating four- and six-cycles. -/
theorem boxDimerMoveGraph_connected (n₁ n₂ n₃ : ℕ)
    (h₁ : 2 ≤ n₁) (h₂ : 2 ≤ n₂) (h₃ : 2 ≤ n₃)
    (hvolume : Even (n₁ * n₂ * n₃)) :
    (PhysicsCommons.PC004168.moveGraph n₁ n₂ n₃).Connected := by
  have := DominoBox.exists_matching hvolume
  refine ⟨fun M N => ?_⟩
  obtain ⟨K, e, h⟩ := DominoBox.reach_of_joined (DominoBox.box_connected n₁ n₂ n₃ hvolume _ _
    (DominoBox.tl_tiling M) (DominoBox.tl_tiling N))
  rwa [DominoBox.tl_inj e] at h
