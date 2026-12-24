import Lax610153.MainTime
import Lax610153Proofs.MachineTheorem
import Lax610153Proofs.MachineGrowth
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.Computing
open Lax610153.CodeLength

open Lax610153.BitStacks Lax610153.MainTime Lax610153.BinaryTime
open Lax610153.Ranking Lax610153.Dissection Lax610153.WeightedAlgorithm

theorem header_length {k : ℕ} (h : 0 < k) : ratBits (1 / (k : ℚ)) ≤ k + 4 := by
  have sign : (k : ℤ).sign = 1 := Int.sign_eq_one_of_pos (by omega)
  simp only [ratBits,one_div,Rat.num_inv,Rat.den_inv,Rat.num_natCast,Rat.den_natCast,sign,
    Int.natAbs_natCast, Nat.cast_one, mul_one, Int.natAbs_one, Nat.log_one_right,
    Nat.cast_eq_zero,Nat.ne_of_gt h, if_false]
  have := Nat.log_le_self 2 k
  omega

theorem on_header {k : ℕ} (pos : 0 < k) : accuracy (1 / (k : ℚ)) = k := by
  rw [accuracy,div_div_cancel₀ (by decide : (1:ℚ) ≠ 0),Nat.ceil_natCast,max_eq_right pos]

theorem move_header {n k : ℕ} (B : Fin n → Box ℚ) (v : Fin n → ℚ) (pos : 0 < k) :
    inputLength (1 / (k : ℚ)) B v + 2 ≤
      (max n 2) ^ (k+4) * (instanceLength B v + 2) := by
  have index : k+4 < (max n 2) ^ (k+4) :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (le_max_right _ _) _)
  have eq : inputLength (1 / (k : ℚ)) B v + 2 =
      ratBits (1 / (k : ℚ)) + (instanceLength B v + 2) := by
    unfold inputLength instanceLength
    omega
  rw [eq]
  refine le_trans ?_ (Nat.mul_le_mul_right _ index)
  rw [Nat.succ_mul]
  exact Nat.add_le_add_right ((header_length pos).trans (Nat.le_mul_of_pos_right _ (by omega))) _

theorem total_padded (d n W N : ℕ) (hd : 0 < d) :
    Lax610153.BinaryTime.allowance d n W N ≤ (max n 2) ^ (d*W) * (N+2)^d := by
  unfold Lax610153.BinaryTime.allowance
  apply Nat.mul_le_mul_right
  split
  · exact (Nat.pow_le_pow_left (le_max_right n 2) n).trans
      (Nat.pow_le_pow_right (by omega) ((by omega : n ≤ W).trans (Nat.le_mul_of_pos_left _ hd)))
  · exact Nat.pow_le_pow_left (le_max_left _ _) _

theorem budget_header {n k d C : ℕ} (B : Fin n → Box ℚ) (v : Fin n → ℚ)
    (hk : 0 < k) (hd : 0 < d)
    (bound : d * (width k + k + 4) ≤ exponent C k) :
    Lax610153.BinaryTime.allowance d n (width (accuracy (1 / (k : ℚ))))
        (inputLength (1 / (k : ℚ)) B v) ≤
      (max n 2) ^ exponent C k * (instanceLength B v + 2)^d := by
  rw [on_header hk]
  refine (total_padded _ _ _ _ hd).trans
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (move_header B v hk) d)).trans ?_)
  rw [mul_pow,← Nat.mul_assoc,← pow_mul,← pow_add]
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_right (by omega)
  rw [Nat.mul_comm (k+4), ← Nat.mul_add, ← Nat.add_assoc]
  exact bound

open Lax263307.WeightedIndependentSet

/-- Theorem 1, including a real tolerance fixed before the input.
The binary program takes the exact rational header as a constant.
The time bound absorbs even that header into the exponent. -/
theorem inner_exponent_bound (C : ℕ) {ε : ℝ} (pos : 0 < ε) (small : ε ≤ 1/2) :
    let k := ⌈1 / ε⌉₊
    ((C*k*(Nat.log 2 k+1) : ℕ) : ℝ) ≤ (6*C:ℝ) * (1 / ε) * Real.logb 2 (1 / ε) := by
  intro k
  have half : 2 ≤ 1 / ε := (le_div_iff₀ pos).mpr (by linarith)
  obtain ⟨hk,bound,_⟩ := machine_rounding pos (by linarith)
  have one : Real.logb 2 2 = 1 := by
    unfold Real.logb
    exact div_self (Real.log_pos (by norm_num)).ne'
  have lp := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by norm_num) half
  rw [one] at lp
  have grow : (2:ℝ) ^ (Nat.log 2 k) ≤ 2 * (1 / ε) := by
    refine le_trans ?_ bound
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.ne_of_gt hk)
  have lg := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) grow
  rw [Real.logb_pow,Real.logb_mul (by norm_num) (by positivity),one] at lg
  have ub : (Nat.log 2 k:ℝ) + 1 ≤ 3 * Real.logb 2 (1 / ε) := by linarith
  push_cast
  calc
    _ ≤ (C:ℝ) * (2 * (1 / ε)) * (3 * Real.logb 2 (1 / ε)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left bound (by positivity)) ub
        (by positivity) (by positivity)
    _ = _ := by ring

end Lax610153Proofs
