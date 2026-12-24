import Lax610153Proofs.Guarantee
import Lax610153Proofs.Tabulation
import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Regions Lax610153.Dissection
open Lax610153.DynamicProgram Lax610153.Tabulation Lax263307.WeightedIndependentSet

theorem rounded_accuracy (k₀ : ℕ) (hk₀ : 0 < k₀) (ε : ℝ) (he : 0 < ε) :
    let k := max k₀ ⌈1 / ε⌉₊
    0 < k ∧ 1 / (k : ℝ) ≤ ε := by
  let k := max k₀ ⌈1 / ε⌉₊
  have pos : 0 < k := hk₀.trans_le (le_max_left _ _)
  have hc : 1 / ε ≤ (k : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  refine ⟨pos, (div_le_iff₀ (Nat.cast_pos.mpr pos)).mpr ?_⟩
  rw [mul_comm]
  exact (div_le_iff₀ he).mp hc

theorem real_guarantee (ε : ℝ) (k : ℕ) (hle : 1 / (k : ℝ) ≤ ε)
    (bound : DissectionBound (1 / (k : ℚ)) (width k))
    {n : ℕ} (a : Bool) (R : Fin n → Box ℚ) (hr : ∀ i, proper (R i))
    (w : Fin n → ℚ) (hw : ∀ i, 0 ≤ w i) (D : Descriptions n)
    (enum : width k ≤ n → Enumerates (rankBox a R) (width k) (frame n) D) :
    let I := run D (width k) (graph (rankBox a R)) w
    Independent a R I ∧
      ∀ S : Family n, Independent a R S → (1 - ε) * (weight w S : ℝ) ≤ (weight w I : ℝ) := by
  have geom := bound a R hr w hw _ (ranked_frame a R)
  have h := input_approximation (width k) D w a R hr hw (1 / (k : ℚ))
    (div_nonneg zero_le_one (Nat.cast_nonneg _)) enum (fun _ => geom)
  rw [run_eq_answer]
  refine ⟨h.1, fun S hs => ?_⟩
  have hn : 0 ≤ weight w S := Finset.sum_nonneg fun i _ => hw i
  have hc := Rat.cast_le (K := ℝ) |>.mpr (h.2 S hs)
  push_cast at hc
  exact le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hle 1)
    (Rat.cast_nonneg.mpr hn)) hc

end Lax610153Proofs
