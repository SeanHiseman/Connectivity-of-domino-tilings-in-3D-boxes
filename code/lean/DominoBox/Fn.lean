import DominoBox.Defs
import Mathlib.Tactic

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
