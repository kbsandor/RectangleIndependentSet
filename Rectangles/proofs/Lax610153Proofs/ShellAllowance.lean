import Lax610153.Definitions
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The shell allowance and its total weight
-/

namespace Lax610153Proofs

open Lax610153.Definitions

/-- Each exceptional shell receives an additional allowance of
sixteen times its own weight. -/
def allowance {n : ℕ} (w : Fin n → ℚ) (E : Family n) (r : ℕ) (i : Fin n) : ℚ :=
  (if i ∈ E then 16 * w i else 0) + 1 / (2 * (r : ℚ)) * w i

theorem allowance_nn {n : ℕ} (w : Fin n → ℚ) (E : Family n) (r : ℕ)
    (nn : ∀ i, 0 ≤ w i) : ∀ i, 0 ≤ allowance w E r i := by
  intro i
  unfold allowance
  apply add_nonneg
  · split
    · exact mul_nonneg (by norm_num) (nn i)
    · exact le_rfl
  · exact mul_nonneg (by positivity) (nn i)

theorem allowance_sum {n : ℕ} (w : Fin n → ℚ) (E : Family n) (r : ℕ) (X : Family n) :
    (∑ i ∈ X, allowance w E r i) =
      16 * (∑ i ∈ X ∩ E, w i) + 1 / (2 * (r : ℚ)) * ∑ i ∈ X, w i := by
  unfold allowance
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    ← Finset.mul_sum, ← Finset.mul_sum]

/-- The exceptional-weight budget and the uniform shell charge add up to
at most the total input weight divided by the modulus. -/
theorem allowance_bound {n : ℕ} (w : Fin n → ℚ) (V E : Family n) (r : ℕ) (hr : 0 < r)
    (small : ∑ i ∈ E, w i ≤ 2 * (1 / (64 * (r : ℚ))) * ∑ i ∈ V, w i)
    (sub : E ⊆ V) :
    (∑ i ∈ V, allowance w E r i) ≤ (1 / (r : ℚ)) * ∑ i ∈ V, w i := by
  rw [allowance_sum, Finset.inter_eq_right.mpr sub]
  have pos : (r : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hr
  calc
    _ ≤ 16 * (2 * (1 / (64 * (r : ℚ))) * ∑ i ∈ V, w i) +
        1 / (2 * (r : ℚ)) * ∑ i ∈ V, w i :=
      add_le_add (mul_le_mul_of_nonneg_left small (by norm_num)) le_rfl
    _ = _ := by field_simp; ring

end Lax610153Proofs
