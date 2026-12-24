import Lax610153.CappedWidth
import Lax610153.Dissection

namespace Lax610153Proofs

open Lax610153.CappedWidth

theorem clamp_mul_left (cap a b : ℕ) :
    min cap (min cap a * b) = min cap (a*b) := by
  rw [min_mul_of_nonneg cap a (Nat.zero_le b)]
  by_cases zero : b = 0
  · simp [zero]
  · have grows : cap ≤ cap*b := by
      calc
        cap = cap*1 := by simp
        _ ≤ cap*b := Nat.mul_le_mul_left cap (Nat.pos_of_ne_zero zero)
    rw [← min_assoc, min_eq_left grows]

private theorem clamp_mul_right (cap a b : ℕ) :
    min cap (a * min cap b) = min cap (a*b) := by
  simpa only [mul_comm a] using clamp_mul_left cap b a

private theorem capped_mul_eq (cap a b : ℕ) :
    cappedMul cap a b = min cap (a*b) := by
  simp only [cappedMul, clamp_mul_left, clamp_mul_right]

theorem capped_pow_eq (cap base exponent : ℕ) :
    cappedPow cap base exponent = min cap (base^exponent) := by
  induction exponent using Nat.strong_induction_on with
  | h exponent ih =>
    rw [cappedPow]
    split
    · rename_i zero
      simp [zero]
    · rename_i nonzero
      have halfSmall : exponent / 2 < exponent :=
        Nat.div_lt_self (Nat.pos_of_ne_zero nonzero) (by decide)
      simp only [ih _ halfSmall]
      by_cases even : exponent % 2 = 0
      · have halfSum : exponent/2 + exponent/2 = exponent := by omega
        simp only [even, if_true, capped_mul_eq, clamp_mul_left, clamp_mul_right,
          ← pow_add, halfSum]
      · have halfSum : exponent/2 + exponent/2 + 1 = exponent := by omega
        simp only [even, if_false, capped_mul_eq, clamp_mul_left, clamp_mul_right,
          ← pow_add, ← pow_succ, halfSum]

private theorem clamp_pow_base (cap base exponent : ℕ) :
    min cap ((min cap base)^exponent) = min cap (base^exponent) := by
  by_cases small : base ≤ cap
  · simp [min_eq_right small]
  · cases exponent with
    | zero => simp
    | succ k =>
      have grows : cap ≤ cap^(k+1) := Nat.le_pow (Nat.succ_pos k)
      have exceeds : cap ≤ base := le_of_not_ge small
      have bound : cap ≤ base^(k+1) := exceeds.trans (Nat.le_pow (Nat.succ_pos k))
      simp only [min_eq_left exceeds, min_eq_left grows, min_eq_left bound]

private theorem clamp_two_exp (cap exponent : ℕ) :
    min cap ((2:ℕ)^(min cap exponent)) = min cap ((2:ℕ)^exponent) := by
  by_cases small : exponent ≤ cap
  · simp [min_eq_right small]
  · have exceeds : cap ≤ exponent := le_of_not_ge small
    have grows : cap ≤ (2:ℕ)^cap := Nat.lt_two_pow_self.le
    have bound : cap ≤ (2:ℕ)^exponent :=
      grows.trans (Nat.pow_le_pow_right (by decide) exceeds)
    simp only [min_eq_left exceeds, min_eq_left grows, min_eq_left bound]

/-- Capped evaluation agrees with the exact dissection width, including
zero parameters. -/
theorem capped_width (n k : ℕ) :
    cappedWidth n k = min (n+1) (Lax610153.Dissection.width k) := by
  simp only [cappedWidth, Lax610153.Dissection.width, capped_pow_eq, capped_mul_eq,
    clamp_mul_left, clamp_mul_right, clamp_pow_base, clamp_two_exp, pow_succ _ 2, pow_two]

end Lax610153Proofs
