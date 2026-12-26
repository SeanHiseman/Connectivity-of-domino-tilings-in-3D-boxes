import DominoBox.Fn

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
