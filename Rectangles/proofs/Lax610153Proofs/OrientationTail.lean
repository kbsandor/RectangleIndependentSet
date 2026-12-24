import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# A finite orientation tail bound
-/

namespace Lax610153Proofs

open scoped Classical
open Finset

private noncomputable def orientationMoment {n : ℕ} (W : Finset (Fin n)) (v : Bool)
    (b : Fin n → Bool) : ℝ :=
  ∏ i ∈ W, if b i = v then 1 / 2 else 3 / 2

private theorem orientation_moment_sum {n : ℕ} (W : Finset (Fin n)) (v : Bool) :
    (∑ b : Fin n → Bool, orientationMoment W v b) =
      ((Finset.univ : Finset (Fin n → Bool)).card : ℝ) := by
  let factor (i : Fin n) (color : Bool) : ℝ :=
    if i ∈ W then if color = v then 1 / 2 else 3 / 2 else 1
  have total (i : Fin n) : (∑ color : Bool, factor i color) = 2 := by
    by_cases hi : i ∈ W <;> cases v <;> norm_num [factor, hi, Fintype.univ_bool]
  calc
    _ = ∑ b : Fin n → Bool, ∏ i : Fin n, factor i (b i) :=
      Finset.sum_congr rfl fun b _ =>
        (Fintype.prod_ite_mem W (fun i => if b i = v then (1 / 2 : ℝ) else 3 / 2)).symm
    _ = ∏ i : Fin n, ∑ color : Bool, factor i color := (Fintype.prod_sum factor).symm
    _ = ∏ _ : Fin n, (2 : ℝ) := Finset.prod_congr rfl (fun i _ => total i)
    _ = _ := by simp

private theorem exp_half_bound : Real.exp (1 / 2) ≤ 27 / 16 := by
  apply (pow_le_pow_iff_left₀ (Real.exp_nonneg _) (by norm_num) (by decide : (2 : ℕ) ≠ 0)).mp
  rw [← Real.exp_nat_mul, show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num]
  exact Real.exp_one_lt_d9.le.trans (by norm_num)

private theorem large_orientation_moment {n : ℕ} (W : Finset (Fin n)) (v : Bool)
    (b : Fin n → Bool) (rare : 4 * (W.filter (fun i => b i = v)).card < W.card) :
    Real.exp ((W.card : ℝ) / 8) ≤ orientationMoment W v b := by
  let matchCount := (W.filter (fun i => b i = v)).card
  let others := (W.filter (fun i => b i ≠ v)).card
  have counts : matchCount + others = W.card :=
    Finset.card_filter_add_card_filter_not (s := W) (fun i => b i = v)
  have moment : orientationMoment W v b * (3 : ℝ)^matchCount = (3 / 2 : ℝ)^W.card := by
    unfold orientationMoment
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    change (1 / 2 : ℝ)^matchCount * (3 / 2 : ℝ)^others * (3 : ℝ)^matchCount = _
    calc
      _ = (1 / 2 * 3 : ℝ)^matchCount * (3 / 2 : ℝ)^others := by rw [mul_pow]; exact mul_right_comm _ _ _
      _ = _ := by rw [show (1 / 2 * 3 : ℝ) = 3 / 2 by norm_num, ← pow_add, counts]
  have expFourth : Real.exp ((W.card : ℝ) / 8)^4 = Real.exp (1 / 2)^W.card := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have momentFourth :
      orientationMoment W v b ^ 4 * (3 : ℝ)^(4 * matchCount) = ((3 / 2 : ℝ)^4)^W.card := by
    calc
      _ = (orientationMoment W v b * (3 : ℝ)^matchCount)^4 := by
        rw [mul_pow, ← pow_mul, Nat.mul_comm matchCount 4]
      _ = ((3 / 2 : ℝ)^W.card)^4 := congrArg (fun x : ℝ => x^4) moment
      _ = _ := by rw [← pow_mul, ← pow_mul, Nat.mul_comm W.card 4]
  have scaled : Real.exp (1 / 2) * 3 ≤ (3 / 2 : ℝ)^4 := by
    calc
      _ ≤ (27 / 16 : ℝ) * 3 := mul_le_mul_of_nonneg_right exp_half_bound (by norm_num)
      _ = _ := by norm_num
  have cmp : Real.exp ((W.card : ℝ) / 8)^4 * (3 : ℝ)^(4 * matchCount) ≤
      orientationMoment W v b ^ 4 * (3 : ℝ)^(4 * matchCount) := by
    rw [expFourth, momentFourth]
    calc
      _ ≤ Real.exp (1 / 2)^W.card * (3 : ℝ)^W.card :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) rare.le) (by positivity)
      _ = (Real.exp (1 / 2) * 3)^W.card := (mul_pow _ _ _).symm
      _ ≤ _ := pow_le_pow_left₀ (by positivity) scaled _
  have powers := le_of_mul_le_mul_right cmp (by positivity)
  have nonnegative : 0 ≤ orientationMoment W v b :=
    Finset.prod_nonneg fun i _ => by split <;> norm_num
  exact (pow_le_pow_iff_left₀ (Real.exp_nonneg _) nonnegative (by decide : (4 : ℕ) ≠ 0)).mp powers

/-- Among all orientations, the fraction having fewer than one quarter
of the designated coordinates in direction `v` is at most
`exp (-W.card / 8)`. -/
theorem orientation_tail (n : ℕ) (W : Finset (Fin n)) (v : Bool) :
    (((Finset.univ : Finset (Fin n → Bool)).filter
      (fun b => 4 * (W.filter (fun i => b i = v)).card < W.card)).card : ℝ) ≤
      Real.exp (-(W.card : ℝ) / 8) * ((Finset.univ : Finset (Fin n → Bool)).card : ℝ) := by
  let bad := (Finset.univ : Finset (Fin n → Bool)).filter
    (fun b => 4 * (W.filter (fun i => b i = v)).card < W.card)
  have bound : (bad.card : ℝ) * Real.exp ((W.card : ℝ) / 8) ≤
      ((Finset.univ : Finset (Fin n → Bool)).card : ℝ) := by
    calc
      _ = ∑ _ ∈ bad, Real.exp ((W.card : ℝ) / 8) := by simp
      _ ≤ ∑ b ∈ bad, orientationMoment W v b :=
        Finset.sum_le_sum fun b hb => large_orientation_moment W v b (Finset.mem_filter.mp hb).2
      _ ≤ ∑ b : Fin n → Bool, orientationMoment W v b := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        intro b _ _
        exact Finset.prod_nonneg fun i _ => by split <;> norm_num
      _ = _ := orientation_moment_sum W v
  have divided := (le_div_iff₀ (Real.exp_pos _)).mpr bound
  rw [div_eq_mul_inv, ← Real.exp_neg] at divided
  simpa only [neg_div, mul_comm] using divided

end Lax610153Proofs
