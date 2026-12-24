import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Log

namespace Lax610153Proofs

/-- An explicit logarithmic window length for the exponential loss
estimate. The integer `r` is the reciprocal accuracy parameter. -/
theorem window_scale (r : ℕ) (hr : 0 < r) :
    ∃ t : ℕ, 8 ≤ t ∧ t ≤ 2048 * (Nat.log 2 r + 1) ∧
      8 * (t : ℝ)^2 * Real.exp (-(t : ℝ)/8) ≤ 1/(64*(r : ℝ)) := by
  let h := Nat.log 2 r + 1
  let t := 2048*h
  have hPos : 0 < h := Nat.succ_pos _
  have rBound : (r : ℝ) ≤ (2 : ℝ)^h := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (b := 2) (by decide) r).le
  have hBound : (h : ℝ) ≤ (2 : ℝ)^h := by
    exact_mod_cast h.lt_two_pow_self.le
  have powerBound : (2 : ℝ)^(31+(h*2+h)) ≤ (2 : ℝ)^(256*h) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have expTwo : (2 : ℝ) ≤ Real.exp 1 := by
    have estimate := Real.add_one_le_exp (1 : ℝ)
    norm_num at estimate
    exact estimate
  have scale : (t : ℝ)/8 = ((256*h : ℕ) : ℝ) * 1 := by
    simp only [t,Nat.cast_mul,Nat.cast_ofNat,mul_one]
    ring
  have growth : 8 * (t : ℝ)^2 * (64*(r : ℝ)) ≤ Real.exp ((t : ℝ)/8) := by
    calc
      _ = (2 : ℝ)^31 * ((h : ℝ)^2*(r : ℝ)) := by
        simp only [t,Nat.cast_mul,Nat.cast_ofNat]
        ring
      _ ≤ (2 : ℝ)^31 * (((2 : ℝ)^h)^2*(2 : ℝ)^h) := by
        gcongr
      _ = (2 : ℝ)^(31+(h*2+h)) := by
        rw [pow_add (2 : ℝ) 31 (h*2+h),pow_add (2 : ℝ) (h*2) h,pow_mul (2 : ℝ) h 2]
      _ ≤ (2 : ℝ)^(256*h) := powerBound
      _ ≤ (Real.exp 1)^(256*h) := pow_le_pow_left₀ (by norm_num) expTwo _
      _ = _ := by rw [scale,Real.exp_nat_mul]
  have denominator : 0 < 64*(r : ℝ) := by
    exact mul_pos (by norm_num) (by exact_mod_cast hr)
  refine ⟨t,by dsimp [t]; omega,le_rfl,?_⟩
  apply (le_div_iff₀ denominator).2
  rw [show -(t : ℝ)/8 = -((t : ℝ)/8) by ring,Real.exp_neg]
  calc
    _ = (8*(t : ℝ)^2*(64*(r : ℝ))) * (Real.exp ((t : ℝ)/8))⁻¹ := by ring
    _ ≤ Real.exp ((t : ℝ)/8) * (Real.exp ((t : ℝ)/8))⁻¹ :=
      mul_le_mul_of_nonneg_right growth (by positivity)
    _ = 1 := mul_inv_cancel₀ (Real.exp_ne_zero _)

end Lax610153Proofs
