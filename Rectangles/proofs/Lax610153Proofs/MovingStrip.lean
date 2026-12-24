import Lax610153.CyclicStrip
import Lax610153Proofs.MovingBlock
import Lax610153Proofs.OpenIndex
import Lax610153Proofs.PositionRanks

namespace Lax610153Proofs
open Lax610153.Bands Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation
open Lax610153.Paths Lax610153.Returns Lax610153.CyclicStrip

/-- Each arc advances one position among the rows of a moving block. The final
return leaves the block, so either direction has fewer edges than positions. -/
theorem moving_strip {s : ℕ} {C : Cycle s} (c : Regular C) {z : ℝ}
    (_hz : z ∈ time '' C.base) (moves : C.h z ≠ z) :
    short (edges C (part C (block C.h C.num s C.shift z))) (s * C.len - 1) := by
  obtain ⟨R, _, apart, cover, next, leaves, _⟩ := moving_block_rows c.numbering C.shift moves
  let slot (a : Tick) (k : ℕ) :=
    ∃ b < s, ∃ x ∈ C.base, time x ∈ R b ∧
      ∃ i < C.len, C.row i x = a ∧ k = b * C.len + i
  have order := opening_order (Nat.zero_lt_of_lt C.shift.isLt) c.positive
  have range (a : Tick) (k : ℕ) (ha : slot a k) : k < s * C.len := by
    obtain ⟨b, hb, _, _, _, i, hi, _, rfl⟩ := ha
    exact (order.2.1 b i hb hi).1
  have uniq : ∀ a b i j, slot a i → slot b j → a.1 = b.1 → i = j ∧ a = b := by
    rintro _ _ _ _ ⟨b, hb, x, hx, rx, i, hi, rfl, rfl⟩
      ⟨d, hd, y, hy, ry, j, hj, rfl, rfl⟩ eq
    obtain ⟨rfl, rfl⟩ := c.unique i hi j hj x hx y hy eq
    have rowEq : b = d := by
      by_contra distinct
      exact Set.disjoint_left.mp (apart b d hb hd distinct) rx ry
    rw [rowEq]
    exact ⟨rfl, rfl⟩
  have step : ∀ a b, arc C (part C (block C.h C.num s C.shift z)) a b →
      ∃ k, slot a k ∧ slot (other b) (k + 1) := by
    rintro _ _ ⟨x, hx, i, hi, y, hy, j, hj, advance, rfl, rfl⟩
    obtain ⟨b, hb, rx⟩ := (cover (time x)).mp hx.2
    rw [other_other]
    refine ⟨b * C.len + i, ⟨b, hb, x, hx.1, rx, i, hi, rfl, rfl⟩, ?_⟩
    rcases advance with ⟨within, sameBase, sameRow⟩ | ⟨last, hit, rfl⟩
    · subst y
      subst j
      exact ⟨b, hb, x, hx.1, rx, i + 1, within, rfl, Nat.add_assoc _ _ _⟩
    · have more : b + 1 < s := by
        by_contra endBlock
        have terminal : time x ∈ R (s - 1) := (show b = s - 1 by omega) ▸ rx
        exact leaves (time x) terminal (hit ▸ hy.2)
      have ry : time y ∈ R (b + 1) := by
        rw [hit, ← next b more]
        exact Set.mem_image_of_mem C.h rx
      exact ⟨b + 1, more, y, hy.1, ry, 0, c.positive, rfl, by rw [Nat.succ_mul]; omega⟩
  intro n a go
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    have lt := position_ranks slot range uniq step go
    omega

end Lax610153Proofs
