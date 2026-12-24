import Mathlib.Algebra.Ring.Periodic
import Mathlib.Order.Interval.Set.Defs
import Lean.Elab.Tactic.Omega

namespace Lax610153Proofs

/-- Two integer sequences of positive periods at most `s` agree everywhere
if they agree on `2 * s` consecutive positions. -/
theorem periodic_unique {α : Type*} (f g : ℤ → α) (p q s : ℤ)
    (hp : 0 < p) (hq : 0 < q) (hps : p ≤ s) (hqs : q ≤ s)
    (fp : Function.Periodic f p) (gq : Function.Periodic g q) (a : ℤ)
    (agree : ∀ i ∈ Set.Ico a (a + 2 * s), f i = g i) : f = g := by
  -- Subtracting a multiple of the period preserves every shifted value.
  have reduce {h : ℤ → α} {r : ℤ} (period : Function.Periodic h r) (i t : ℤ) :
      h (i + t) = h (a + (i - a) % r + t) := by
    have split := Int.emod_add_ediv_mul (i - a) r
    have shift : i + t = a + (i - a) % r + t + (i - a) / r * r := by omega
    rw [shift]
    exact period.int_mul _ _
  have residue_bounds (i r : ℤ) (hr : 0 < r) :
      a ≤ a + (i - a) % r ∧ a + (i - a) % r < a + r := by
    have nonneg := Int.emod_nonneg (i - a) hr.ne'
    have lt := Int.emod_lt_of_pos (i - a) hr
    omega
  have fq : Function.Periodic f q := by
    intro i
    let j := a + (i - a) % p
    have bounds : a ≤ j ∧ j < a + p := residue_bounds i p hp
    have hj : j ∈ Set.Ico a (a + 2 * s) := ⟨bounds.1, by omega⟩
    have hjq : j + q ∈ Set.Ico a (a + 2 * s) := ⟨by omega, by omega⟩
    calc
      f (i + q) = f (j + q) := reduce fp i q
      _ = g (j + q) := agree _ hjq
      _ = g j := gq j
      _ = f j := (agree _ hj).symm
      _ = f i := by simpa only [add_zero] using (reduce fp i 0).symm
  -- Both functions now have period q, so take the same representative.
  funext i
  let j := a + (i - a) % q
  have bounds : a ≤ j ∧ j < a + q := residue_bounds i q hq
  have hj : j ∈ Set.Ico a (a + 2 * s) := ⟨bounds.1, by omega⟩
  calc
    f i = f j := by simpa only [add_zero] using reduce fq i 0
    _ = g j := agree _ hj
    _ = g i := by simpa only [add_zero] using (reduce gq i 0).symm


end Lax610153Proofs
