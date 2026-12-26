import DominoBox.Trit
import DominoBox.Local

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
