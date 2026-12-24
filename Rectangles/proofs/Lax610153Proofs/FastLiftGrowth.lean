import Lax610153Proofs.FastLiftParameters

namespace Lax610153Proofs

open Lax610153.FastLift
open Lax610153.Versions (base)

theorem fast_Z_growth (k : ℕ) (hk : 0 < k) :
    Z k ≤ 2^(73000*k*(Nat.log 2 k + 1)) := by
  let b := Nat.log 2 k + 1
  let q := k*b
  have hb : 1 ≤ b := Nat.le_add_left _ _
  have bq : b ≤ q := by simpa only [one_mul] using Nat.mul_le_mul_right b (show 1 ≤ k from hk)
  have rle : k ≤ 2^b := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k).le
  have mle : m k ≤ 2^(10+b) := calc
    m k = 2^10*k := by rw [show (2:ℕ)^10 = 1024 by decide]; unfold m; omega
    _ ≤ 2^10*2^b := Nat.mul_le_mul_left _ rle
    _ = 2^(10+b) := (pow_add 2 10 b).symm
  have sle : s k ≤ 2^(20+2*b) := calc
    s k ≤ (2^(10+b))^2 := Nat.pow_le_pow_left mle 2
    _ = 2^(20+2*b) := by rw [← pow_mul]; congr 1; omega
  have basele : base (s k) ≤ 2^(71*b) := calc
    base (s k) ≤ 2^5*(2^(20+2*b))^3 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left sle 3)
    _ = 2^(5+(20+2*b)*3) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2^(71*b) := Nat.pow_le_pow_right (by decide) (by omega)
  have kle : (base (s k))^(m k) ≤ 2^(72704*q) := calc
    _ ≤ (2^(71*b))^(m k) := Nat.pow_le_pow_left basele _
    _ = _ := by rw [← pow_mul]; congr 1; unfold m q; ring
  change Z k ≤ 2^(73000*k*b)
  rw [Nat.mul_assoc]
  calc
    Z k ≤ 2^(10+b)*2^(20+2*b)*2^(72704*q) := Nat.mul_le_mul (Nat.mul_le_mul mle sle) kle
    _ = 2^((10+b)+(20+2*b)+72704*q) := by simp only [pow_add]
    _ ≤ 2^(73000*q) := Nat.pow_le_pow_right (by decide) (by omega)

set_option exponentiation.threshold 9000 in
theorem fast_gap_exponent (k : ℕ) (hk : 0 < k) :
    Nat.clog 2 ((C k)^4 * H k) ≤ 635976000*k*(Nat.log 2 k + 1) := by
  apply Nat.clog_le_of_le_pow
  rw [fast_scale_target]
  calc
    (Z k)^8712 ≤ (2^(73000*k*(Nat.log 2 k + 1)))^8712 :=
      Nat.pow_le_pow_left (fast_Z_growth k hk) _
    _ = 2^(635976000*k*(Nat.log 2 k + 1)) := by rw [← pow_mul]; congr 1; ring

/-- The faster width is singly exponential in k times one plus its
binary logarithm. The constant is explicit for the implementation. -/
theorem fast_width_growth (k : ℕ) (hk : 0 < k) :
    width k ≤ 2^(90000000000*k*(Nat.log 2 k + 1)) := by
  unfold width gap
  calc
    _ ≤ (2^(635976000*k*(Nat.log 2 k + 1)))^130 :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) (fast_gap_exponent k hk)) 130
    _ = 2^(82676880000*k*(Nat.log 2 k + 1)) := by rw [← pow_mul]; congr 1; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))

theorem fast_budget_growth (k : ℕ) (hk : 0 < k) :
    budget k ≤ 2^(90000000000*k*(Nat.log 2 k + 1)) :=
  (Nat.pow_le_pow_right (pow_pos (by decide : 0 < (2:ℕ)) _) (by decide : 17 ≤ 130)).trans
    (fast_width_growth k hk)

end Lax610153Proofs
