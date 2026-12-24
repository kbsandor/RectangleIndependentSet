import Lax610153.Definitions
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Log
import Mathlib.Data.Rat.Floor

namespace Lax610153Proofs
open Lax610153.Definitions
open scoped BigOperators

/-- Every positive rational weight belongs to a dyadic class, including
weights below one whose class indices are negative. -/
theorem dyadic_classes {n : ℕ} (w : Fin n → ℚ) :
    ∃ k : Fin n → ℤ, ∀ i, 0 < w i → (2 : ℚ)^k i ≤ w i ∧ w i < (2 : ℚ)^(k i + 1) := by
  refine ⟨fun i => Int.log 2 (w i), fun i hi => ?_⟩
  exact ⟨Int.zpow_log_le_self (by decide : 1 < 2) hi,
    Int.lt_zpow_succ_log_self (by decide : 1 < 2) (w i)⟩

/-- Summing the weights of the classes counts each actual index once. -/
theorem sum_classes {n : ℕ} (V : Family n) (k : Fin n → ℤ) (w : Fin n → ℝ) :
    ∑ j ∈ V.image k, ∑ i ∈ V.filter (fun i => k i = j), w i = ∑ i ∈ V, w i :=
  Finset.sum_fiberwise_of_maps_to (fun _ hi => Finset.mem_image_of_mem k hi) w

end Lax610153Proofs
