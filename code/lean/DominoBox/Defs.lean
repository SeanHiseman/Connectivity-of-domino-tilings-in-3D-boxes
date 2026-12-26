import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Logic.Relation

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
