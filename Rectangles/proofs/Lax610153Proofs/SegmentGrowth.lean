import Lax610153Proofs.SegmentMilestone
import Mathlib.Data.Nat.Log

namespace Lax610153Proofs
open Lax610153.Versions (base)

private theorem segment_exponent (r : ℕ) (hr : 0 < r) :
    let m := 16*(64*r)
    let s := 40*(64*r)
    let C := ((m*s*(base s)^m)^32)^4
    let a := 8*C^2*(64*r)
    400 + 130*a ≤ 2^(100000000*r*(Nat.log 2 r + 1)) := by
  let b := Nat.log 2 r + 1
  let q := r*b
  let m := 16*(64*r)
  let s := 40*(64*r)
  let A := m*s*(base s)^m
  let C := ((A)^32)^4
  let a := 8*C^2*(64*r)
  change 400 + 130*a ≤ 2^(100000000*r*b)
  have hb : 1 ≤ b := Nat.le_add_left _ _
  have bq : b ≤ q := by
    simpa only [one_mul] using Nat.mul_le_mul_right b (show 1 ≤ r from hr)
  have rle : r ≤ 2^b := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) r).le
  have mle : m ≤ 2^(10+b) := calc
    m = 2^10*r := by rw [show (2:ℕ)^10 = 1024 by decide]; dsimp only [m]; omega
    _ ≤ 2^10*2^b := Nat.mul_le_mul_left _ rle
    _ = 2^(10+b) := (pow_add 2 10 b).symm
  have sle : s ≤ 2^(12+b) := calc
    s ≤ 2^12*r := by
      dsimp only [s]
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right r (by decide)
    _ ≤ 2^12*2^b := Nat.mul_le_mul_left _ rle
    _ = 2^(12+b) := (pow_add 2 12 b).symm
  have basele : base s ≤ 2^(44*b) := calc
    base s ≤ 2^5*(2^(12+b))^3 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left sle 3)
    _ = 2^(5+(12+b)*3) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2^(44*b) := Nat.pow_le_pow_right (by decide) (by omega)
  have kle : (base s)^m ≤ 2^(45056*q) := calc
    _ ≤ (2^(44*b))^m := Nat.pow_le_pow_left basele m
    _ = _ := by
      rw [← pow_mul]
      congr 1
      dsimp only [m,q]
      ring
  have Ale : A ≤ 2^(46000*q) := calc
    A ≤ 2^(10+b)*2^(12+b)*2^(45056*q) := Nat.mul_le_mul (Nat.mul_le_mul mle sle) kle
    _ = 2^((10+b)+(12+b)+45056*q) := by simp only [pow_add]
    _ ≤ 2^(46000*q) := Nat.pow_le_pow_right (by decide) (by omega)
  have Cle : C^2 ≤ 2^(11776000*q) := calc
    C^2 ≤ (((2^(46000*q))^32)^4)^2 :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.pow_le_pow_left Ale 32) 4) 2
    _ = _ := by
      simp only [← pow_mul]
      congr 1
      ring
  have scale : 64*r ≤ 2^(6+b) := calc
    64*r ≤ 2^6*2^b := Nat.mul_le_mul_left _ rle
    _ = 2^(6+b) := (pow_add 2 6 b).symm
  have ale : a ≤ 2^(11800000*q) := calc
    a ≤ 2^3*2^(11776000*q)*2^(6+b) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left (2^3) Cle) scale
    _ = 2^(3+11776000*q+(6+b)) := by simp only [pow_add]
    _ ≤ 2^(11800000*q) := Nat.pow_le_pow_right (by decide) (by omega)
  have one : 1 ≤ (2:ℕ)^(11800000*q) := pow_pos (by decide : 0 < (2:ℕ)) _
  rw [Nat.mul_assoc 100000000 r b]
  calc
    400 + 130*a ≤ 2^10*2^(11800000*q) := by omega
    _ = 2^(10+11800000*q) := (pow_add 2 10 _).symm
    _ ≤ 2^(100000000*q) := Nat.pow_le_pow_right (by decide) (by omega)

/-- The explicit segment budget is doubly exponential in
(r(1+\lfloor\log_2 r\rfloor)). -/
theorem segment_growth (r : ℕ) (hr : 0 < r) :
    segmentBudget r ≤ 2 ^ (2 ^ (100000000 * r * (Nat.log 2 r + 1))) := by
  let m := 16*(64*r)
  let s := 40*(64*r)
  let C := ((m*s*(base s)^m)^32)^4
  let a := 8*C^2*(64*r)
  have exponent : 400 + 130*a ≤ 2^(100000000*r*(Nat.log 2 r + 1)) :=
    segment_exponent r hr
  have ten : (10:ℕ)^100 ≤ (2^4)^100 := Nat.pow_le_pow_left (by decide) 100
  change 10^100*((2^a)^2)^8 ≤ _
  calc
    _ ≤ (2^4)^100*((2^a)^2)^8 := Nat.mul_le_mul_right _ ten
    _ = 2^(400+16*a) := by
      rw [← pow_mul 2 4 100, ← pow_mul (2^a) 2 8, ← pow_mul 2 a (2*8), ← pow_add]
      congr 1
      omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

/-- The explicit rectangle width has the same double-exponential upper
bound as the segment budget. -/
theorem dissection_width_growth (r : ℕ) (hr : 0 < r) :
    Lax610153.Dissection.width r ≤ 2 ^ (2 ^ (100000000 * r * (Nat.log 2 r + 1))) := by
  let m := 16*(64*r)
  let s := 40*(64*r)
  let C := ((m*s*(base s)^m)^32)^4
  let a := 8*C^2*(64*r)
  have exponent : 400 + 130*a ≤ 2^(100000000*r*(Nat.log 2 r + 1)) :=
    segment_exponent r hr
  have width : Lax610153.Dissection.width r = 2^(130*a) := segment_parameters_width r
  rw [width]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Lax610153Proofs
