import Lax610153Proofs.FastLiftGrowth
import Lax610153Proofs.GroupedLoss
import Lax610153Proofs.FastTime

namespace Lax610153Proofs
open Lax610153.Versions (base)
open Lax610153.Ranking

/-- The cap field has at most the row count plus one units. Its cost
can be absorbed into the instance-size factor with a constant multiplier. -/
theorem capped_header_length {n : ℕ} (W : ℕ) (B : Fin n → Box ℚ) (v : Fin n → ℚ) :
    Lax610153.FastTime.inputLength W B v + 2 ≤
      2 * (Lax610153.MainTime.instanceLength B v + 2) := by
  unfold Lax610153.FastTime.inputLength Lax610153.MainTime.instanceLength
  have := min_le_left (n+1) W
  omega

/-- Taking the capped budget as an additional input increases the
base-size exponent by no more than the fixed machine constant. -/
theorem capped_allowance_bound {n : ℕ} (d W : ℕ) (B : Fin n → Box ℚ)
    (v : Fin n → ℚ) (hd : 0 < d) :
    Lax610153.BinaryTime.allowance d n W (Lax610153.FastTime.inputLength W B v) ≤
      (max n 2) ^ (d*(W+1)) * (Lax610153.MainTime.instanceLength B v+2)^d := by
  refine (total_padded _ _ _ _ hd).trans ?_
  have grow := Nat.mul_le_mul_left ((max n 2)^(d*W))
    (Nat.pow_le_pow_left (capped_header_length W B v) d)
  refine grow.trans ?_
  rw [mul_pow, ← Nat.mul_assoc, Nat.mul_add, mul_one, pow_add]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_max_right _ _) _))

theorem fast_exponent_absorbs {k W E d : ℕ} (hk : 0 < k)
    (width : W ≤ 2^(E*k*(Nat.log 2 k+1))) :
    d*(W+1) ≤ 2^((E+d+1)*k*(Nat.log 2 k+1)) := by
  let q := k*(Nat.log 2 k+1)
  have qPos : 1 ≤ q := Nat.mul_pos hk (Nat.succ_pos _)
  have width' : W ≤ 2^(E*q) := by simpa only [q, Nat.mul_assoc] using width
  have widthOne : W+1 ≤ 2*2^(E*q) := by
    have := pow_pos (by decide : 0 < (2:ℕ)) (E*q)
    omega
  rw [Nat.mul_assoc (E+d+1)]
  change _ ≤ 2^((E+d+1)*q)
  calc
    _ ≤ 2^d * (2*2^(E*q)) := Nat.mul_le_mul Nat.lt_two_pow_self.le widthOne
    _ = 2^(E*q+d+1) := by
      rw [pow_add _ _ 1,pow_add, pow_one]
      simp only [Nat.mul_comm, Nat.mul_left_comm]
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      rw [show (E+d+1)*q = E*q+(d+1)*q by ring]
      exact Nat.add_le_add_left
        (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (d+1) qPos) _

end Lax610153Proofs
