import DominoBox.Defs
import Mathlib.Tactic

/-!
# Tests of the definitions on small boxes

The searches below use computable lists of moves. `mem_flips`, `mem_trits` and `isTiling_iff` prove
that these lists agree with the definitions in `Defs.lean`. Each `#guard` fails to compile if it is
wrong.
-/

namespace DominoBox

def cells (𝒯 : Finset (Finset Cell)) : Finset Cell := 𝒯.biUnion id

instance (u v : Cell) : Decidable (Perp u v) := by unfold Perp; infer_instance

def flips (𝒯 : Finset (Finset Cell)) : Finset (Finset (Finset Cell)) :=
  ((((cells 𝒯 ×ˢ units).filter fun p => {p.1, p.1 + p.2} ∈ 𝒯) ×ˢ units).filter fun p =>
    Perp p.1.2 p.2 ∧ {p.1.1 + p.2, p.1.1 + p.2 + p.1.2} ∈ 𝒯).image fun p =>
      let c := p.1.1; let u := p.1.2; let v := p.2
      (𝒯 \ {{c, c + u}, {c + v, c + v + u}}) ∪ {{c, c + v}, {c + u, c + u + v}}

def trits (𝒯 : Finset (Finset Cell)) : Finset (Finset (Finset Cell)) :=
  ((((cells 𝒯 ×ˢ units).filter fun p => {p.1, p.1 + p.2} ∈ 𝒯) ×ˢ (units ×ˢ units)).filter fun p =>
    let v := p.1.2; let u := p.2.1; let w := p.2.2; let c := p.1.1 - u
    Perp u v ∧ Perp v w ∧ Perp w u ∧ {c + v, c + v + w} ∈ 𝒯 ∧ {c + w, c + w + u} ∈ 𝒯).image fun p =>
      let v := p.1.2; let u := p.2.1; let w := p.2.2; let c := p.1.1 - u
      (𝒯 \ {{c + u, c + u + v}, {c + v, c + v + w}, {c + w, c + w + u}}) ∪
        {{c + v, c + v + u}, {c + w, c + w + v}, {c + u, c + u + w}}

theorem mem_flips (𝒯 𝒯' : Finset (Finset Cell)) : 𝒯' ∈ flips 𝒯 ↔ Flip 𝒯 𝒯' := by
  simp only [flips, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨⟨c, u⟩, v⟩, ⟨⟨⟨⟨-, hu⟩, h1⟩, hv⟩, hp, h2⟩, rfl⟩
    exact ⟨c, u, hu, v, hv, hp, h1, h2, rfl⟩
  · rintro ⟨c, u, hu, v, hv, hp, h1, h2, rfl⟩
    exact ⟨((c, u), v), ⟨⟨⟨⟨Finset.mem_biUnion.2 ⟨_, h1, by simp⟩, hu⟩, h1⟩, hv⟩, hp, h2⟩, rfl⟩

theorem mem_trits (𝒯 𝒯' : Finset (Finset Cell)) : 𝒯' ∈ trits 𝒯 ↔ Trit 𝒯 𝒯' := by
  simp only [trits, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨⟨x, v⟩, ⟨u, w⟩⟩, ⟨⟨⟨⟨-, hv⟩, h1⟩, hu, hw⟩, p1, p2, p3, h2, h3⟩, rfl⟩
    refine ⟨x - u, u, hu, v, hv, w, hw, p1, p2, p3, ?_, h2, h3, rfl⟩
    simpa using h1
  · rintro ⟨c, u, hu, v, hv, w, hw, p1, p2, p3, h1, h2, h3, rfl⟩
    refine ⟨((c + u, v), (u, w)), ⟨⟨⟨⟨Finset.mem_biUnion.2 ⟨_, h1, by simp⟩, hv⟩, h1⟩, hu, hw⟩, ?_⟩, ?_⟩
    · simp only [add_sub_cancel_right]; exact ⟨p1, p2, p3, h2, h3⟩
    · simp only [add_sub_cancel_right]

def isTiling (R : Finset Cell) (𝒯 : Finset (Finset Cell)) : Bool :=
  (∀ D ∈ 𝒯, D ⊆ R ∧ ∃ c ∈ D, ∃ u ∈ units, D = {c, c + u}) ∧
  ∀ c ∈ R, (𝒯.filter fun D => c ∈ D).card = 1

theorem isTiling_iff (R : Finset Cell) (𝒯 : Finset (Finset Cell)) :
    isTiling R 𝒯 = true ↔ IsTiling R 𝒯 := by
  simp only [isTiling, IsTiling, decide_eq_true_eq]
  refine and_congr ?_ ?_
  · refine forall₂_congr fun D _ => and_congr Iff.rfl ?_
    constructor
    · rintro ⟨c, -, h⟩; exact ⟨c, h⟩
    · rintro ⟨c, u, hu, rfl⟩; exact ⟨c, by simp, u, hu, rfl⟩
  · refine forall₂_congr fun c _ => ?_
    rw [Finset.card_eq_one]
    constructor
    · rintro ⟨D, h⟩
      have h' : ∀ E, (E ∈ 𝒯 ∧ c ∈ E) ↔ E = D := fun E => by
        have h1 : E ∈ (𝒯.filter fun D => c ∈ D) ↔ E = D := by rw [h, Finset.mem_singleton]
        rwa [Finset.mem_filter] at h1
      exact ⟨D, (h' D).2 rfl, fun E hE => (h' E).1 hE⟩
    · rintro ⟨D, h, hu⟩
      refine ⟨D, Finset.ext fun E => ?_⟩
      rw [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun hE => hu E hE, fun e => e ▸ h⟩

/-- all tilings, by filling the first free cell -/
def enum : ℕ → List Cell → List (Finset (Finset Cell))
  | _, [] => [∅]
  | 0, _ => []
  | k + 1, c :: r => [((1, 0, 0) : Cell), (0, 1, 0), (0, 0, 1)].flatMap fun u =>
      if c + u ∈ r then (enum k (r.erase (c + u))).map (insert {c, c + u}) else []

def boxList (a b n : ℕ) : List Cell :=
  (List.range a).flatMap fun x => (List.range b).flatMap fun y => (List.range n).map fun z =>
    ((x : ℤ), (y : ℤ), (z : ℤ))

def tilings (a b n : ℕ) : List (Finset (Finset Cell)) := enum (a * b * n) (boxList a b n)

/-- everything that can be reached from `new` by `moves`, at most `k` rounds -/
def closure (moves : Finset (Finset Cell) → Finset (Finset (Finset Cell))) :
    ℕ → Finset (Finset (Finset Cell)) → Finset (Finset (Finset Cell)) →
    Finset (Finset (Finset Cell))
  | 0, seen, _ => seen
  | k + 1, seen, new =>
      let next := new.biUnion moves \ seen
      if next = ∅ then seen else closure moves k (seen ∪ next) next

def component (moves : Finset (Finset Cell) → Finset (Finset (Finset Cell))) (k : ℕ)
    (l : List (Finset (Finset Cell))) : ℕ := (closure moves k {l.headD ∅} {l.headD ∅}).card

-- 2×2×2: 9 tilings, all of them tilings by the definition, joined by flips and trits
#guard (tilings 2 2 2).length = 9 ∧ (tilings 2 2 2).Nodup
#guard (tilings 2 2 2).all (isTiling (box 2 2 2))
#guard component (fun t => flips t ∪ trits t) 9 (tilings 2 2 2) = 9

-- 3×3×2: 229 tilings, two of them without a flip, all joined by flips and trits, not by flips
#guard (tilings 3 3 2).length = 229 ∧ (tilings 3 3 2).Nodup
#guard (tilings 3 3 2).all (isTiling (box 3 3 2))
#guard ((tilings 3 3 2).filter fun t => flips t = ∅).length = 2
#guard component (fun t => flips t ∪ trits t) 40 (tilings 3 3 2) = 229
#guard component flips 40 (tilings 3 3 2) < 229

end DominoBox
