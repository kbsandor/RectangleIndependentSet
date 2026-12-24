import Lax610153Proofs.PrefixOrder
import Lax610153Proofs.AnchorStep

namespace Lax610153Proofs
open Lax610153.CyclicStrip Lax610153.PrefixOrder
open Lax610153.Groups Lax610153.Bands Lax610153.TimeRanges

variable {s : ℕ} {C : Cycle s}

private theorem reading_at_row (reg : Regular C) {i : ℕ} (hi : i < C.len)
    {x a : Tick} (hx : x ∈ C.base) (atRow : (C.row i x).1 = a.1) (z : ℝ) :
    reading C z a ↔ time x ∈ upto C z := by
  constructor
  · rintro ⟨y, hy, j, hj, eq⟩
    have same := (reg.unique j hj i hi y hy.1 x hx (eq.trans atRow.symm)).2
    exact same ▸ hy.2
  · intro cut
    exact ⟨x, ⟨hx, cut⟩, i, hi, atRow⟩

private theorem read_arc (reg : Regular C) {v : ℝ} {a b : Tick}
    (e : arc C (part C (cluster C v)) a b) (z : ℝ) : reading C z a ↔ reading C z b := by
  obtain ⟨x, hx, i, hi, y, hy, j, hj, step, first, second⟩ := e
  have secondPos := congrArg (fun p : Tick => p.1) second
  rw [reading_at_row reg hi hx.1 (congrArg Prod.fst first) z,
    reading_at_row reg hj hy.1 secondPos z]
  rcases step with ⟨_, same, _⟩ | ⟨_, ret, _⟩
  · rw [same]
  · have blockEq : cluster C v = cluster C (time x) :=
      (block_partition_at (h := C.h) (n := C.num) C.shift v).2 (time x) hx.2
    have member : time y ∈ cluster C (time x) := blockEq ▸ hy.2
    have stepIn : C.h (time x) ∈ cluster C (time x) := ret ▸ member
    have same := (anchor_step reg stepIn).trans (congrArg (anchor C) ret.symm)
    exact upto_same reg member same z

/-- A protected cycle edge has both endpoints in a sweep prefix
whenever it has either endpoint there. -/
theorem cycle_event (reg : Regular C) {a b : Tick} (e : guard C a b) (z : ℝ) :
    reading C z a ↔ reading C z b := by
  obtain ⟨v, _, edge⟩ := e
  rcases edge with forward | backward
  · exact read_arc (v := v) reg forward z
  · exact (read_arc (v := v) reg backward z).symm

/-- The occupied positions along the sweep inherit the prefix order. -/
theorem reading_nested (reg : Regular C) (z t : ℝ) :
    (∀ a, reading C z a → reading C t a) ∨ (∀ a, reading C t a → reading C z a) := by
  have monotone {v w : ℝ} (inc : upto C v ⊆ upto C w) (a : Tick)
      (read : reading C v a) : reading C w a := by
    obtain ⟨x, hx, i, hi, eq⟩ := read
    exact ⟨x, ⟨hx.1, inc hx.2⟩, i, hi, eq⟩
  exact (upto_nested reg z t).imp monotone monotone

end Lax610153Proofs
