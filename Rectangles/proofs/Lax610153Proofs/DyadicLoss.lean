import Lax610153.Definitions
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

namespace Lax610153Proofs

open Lax610153.Definitions

/-- The sum of the upper endpoints of a finite family of dyadic
classes is at most four times the lower endpoint of the maximum class. -/
private theorem dyadic_endpoints (J : Finset ℤ) (b : ℤ)
    (bound : ∀ j ∈ J, j ≤ b) :
    ∑ j ∈ J, (2 : ℚ) ^ (j + 1) ≤ 4 * (2 : ℚ) ^ b := by
  rcases J.eq_empty_or_nonempty with empty | occupied
  · rw [empty, Finset.sum_empty]
    exact mul_nonneg (by decide) (zpow_nonneg (by decide) b)
  let j := J.max' occupied
  have hj : j ∈ J := Finset.max'_mem J occupied
  have prior (i : ℤ) (hi : i ∈ J.erase j) : i ≤ j - 1 := by
    obtain ⟨ne, inJ⟩ := Finset.mem_erase.mp hi
    have le := Finset.le_max' J i inJ
    change i ≤ j at le
    omega
  have rest := dyadic_endpoints (J.erase j) (j - 1) prior
  rw [← Finset.sum_erase_add _ _ hj]
  calc
    _ ≤ 4 * (2 : ℚ) ^ (j - 1) + (2 : ℚ) ^ (j + 1) := add_le_add rest le_rfl
    _ = 4 * (2 : ℚ) ^ j := by
      rw [zpow_sub₀ (by decide : (2 : ℚ) ≠ 0), zpow_add₀ (by decide : (2 : ℚ) ≠ 0)]
      simp only [zpow_one]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by decide) (bound j hj)) (by decide)
termination_by J.card
decreasing_by exact Finset.card_erase_lt_of_mem hj

/-- The combined weight of the short classes in one run is at most
their class-count limit times the geometric sum of class endpoints. -/
theorem short_loss {n : ℕ} (L : Family n) (k : Fin n → ℤ) (w : Fin n → ℚ)
    (t : ℕ) (m : ℚ) (nn : 0 ≤ m)
    (dy : ∀ i ∈ L, (2 : ℚ) ^ k i ≤ w i ∧ w i < (2 : ℚ) ^ (k i + 1))
    (cap : ∀ i ∈ L, w i ≤ m)
    (short : ∀ j ∈ L.image k, (L.filter fun i => k i = j).card ≤ 4*t) :
    ∑ i ∈ L, w i ≤ 16*(t : ℚ)*m := by
  let J := L.image k
  have endpointBound : ∑ j ∈ J, (2 : ℚ) ^ (j + 1) ≤ 4 * m := by
    rcases J.eq_empty_or_nonempty with empty | occupied
    · rw [empty, Finset.sum_empty]
      exact mul_nonneg (by decide) nn
    let j := J.max' occupied
    have hj : j ∈ J := Finset.max'_mem J occupied
    obtain ⟨i, hi, ci⟩ := Finset.mem_image.mp hj
    have top : (2 : ℚ) ^ j ≤ m := ci ▸ (dy i hi).1.trans (cap i hi)
    exact (dyadic_endpoints J j (fun x hx => Finset.le_max' J x hx)).trans
      (mul_le_mul_of_nonneg_left top (by decide))
  have each (j : ℤ) (hj : j ∈ J) :
      ∑ i ∈ L.filter (fun i => k i = j), w i ≤ (4*(t : ℚ)) * (2 : ℚ) ^ (j + 1) := by
    let F := L.filter fun i => k i = j
    have count : (F.card : ℚ) ≤ 4*(t : ℚ) := by exact_mod_cast short j hj
    calc
      _ ≤ ∑ _i ∈ F, (2 : ℚ) ^ (j + 1) := by
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨inL, cls⟩ := Finset.mem_filter.mp hi
        exact cls ▸ (dy i inL).2.le
      _ = (F.card : ℚ) * (2 : ℚ) ^ (j + 1) := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right count (zpow_nonneg (by decide) _)
  have fibers : (∑ j ∈ J, ∑ i ∈ L.filter (fun i => k i = j), w i) = ∑ i ∈ L, w i :=
    Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem k hi) w
  calc
    _ = ∑ j ∈ J, ∑ i ∈ L.filter (fun i => k i = j), w i := fibers.symm
    _ ≤ ∑ j ∈ J, (4*(t : ℚ)) * (2 : ℚ) ^ (j + 1) := Finset.sum_le_sum each
    _ = (4*(t : ℚ)) * (∑ j ∈ J, (2 : ℚ) ^ (j + 1)) := (Finset.mul_sum ..).symm
    _ ≤ (4*(t : ℚ)) * (4*m) :=
      mul_le_mul_of_nonneg_left endpointBound (mul_nonneg (by decide) (Nat.cast_nonneg _))
    _ = _ := by ring

end Lax610153Proofs
