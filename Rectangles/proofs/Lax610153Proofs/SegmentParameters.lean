import Lax610153.Dissection
import Lax610153.Versions
import Mathlib.Tactic.FieldSimp

namespace Lax610153Proofs
open Lax610153.Versions (base)
open Lax610153.Dissection (width)

/-- The explicit choice of parameters meets the scale, repetition,
and rational loss conditions for segment reduction. -/
theorem segment_parameters (k : ℕ) (hk : 0 < k) :
    let ρ : ℚ := 1 / (64*(k:ℚ))
    let m : ℕ := 16*(64*k)
    let s : ℕ := 40*(64*k)
    let K : ℕ := (base s)^m
    let C : ℕ := ((m*s*K)^32)^4
    let a : ℕ := 8*C^2*(64*k)
    4 ≤ m ∧ 4 ≤ s ∧ 0 < a ∧ 2*C ≤ 2^a ∧
      (16:ℚ) ≤ ρ*(m:ℚ) ∧ (40:ℚ) ≤ ρ*(s:ℚ) ∧ 8*(C:ℚ)^2 ≤ ρ*(a:ℚ) := by
  let ρ : ℚ := 1 / (64*(k:ℚ))
  let m : ℕ := 16*(64*k)
  let s : ℕ := 40*(64*k)
  let K : ℕ := (base s)^m
  let C : ℕ := ((m*s*K)^32)^4
  let a : ℕ := 8*C^2*(64*k)
  change 4 ≤ m ∧ 4 ≤ s ∧ 0 < a ∧ 2*C ≤ 2^a ∧
    (16:ℚ) ≤ ρ*(m:ℚ) ∧ (40:ℚ) ≤ ρ*(s:ℚ) ∧ 8*(C:ℚ)^2 ≤ ρ*(a:ℚ)
  have m4 : 4 ≤ m := by dsimp [m]; omega
  have s4 : 4 ≤ s := by dsimp [s]; omega
  have mp : 0 < m := by omega
  have sp : 0 < s := by omega
  have kp : 0 < K := pow_pos (Nat.mul_pos (by decide) (pow_pos sp 3)) _
  have cp : 0 < C := pow_pos (pow_pos (Nat.mul_pos (Nat.mul_pos mp sp) kp) 32) 4
  have den : 0 < 64*k := Nat.mul_pos (by decide) hk
  have ap : 0 < a := Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos cp 2)) den
  have Csq : C ≤ C^2 := by
    simpa only [pow_two, one_mul] using Nat.mul_le_mul_right C (show 1 ≤ C by omega)
  have exp : 2*C ≤ 2^a := calc
    2*C ≤ 8*C := Nat.mul_le_mul_right C (by decide)
    _ ≤ 8*C^2 := Nat.mul_le_mul_left 8 Csq
    _ ≤ a := by
      simpa only [mul_one] using Nat.mul_le_mul_left (8*C^2) (show 1 ≤ 64*k by omega)
    _ ≤ 2^a := (Nat.lt_two_pow_self (n := a)).le
  have hkq : (0:ℚ) < k := by exact_mod_cast hk
  have cancel (x : ℚ) : ρ * (x * (64*(k:ℚ))) = x := by
    dsimp [ρ]
    field_simp [hkq.ne']
  have rateM : ρ*(m:ℚ) = 16 := by
    simpa only [m, Nat.cast_mul, Nat.cast_ofNat] using cancel 16
  have rateS : ρ*(s:ℚ) = 40 := by
    simpa only [s, Nat.cast_mul, Nat.cast_ofNat] using cancel 40
  have rateA : ρ*(a:ℚ) = 8*(C:ℚ)^2 := by
    simpa only [a, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using cancel (8*(C:ℚ)^2)
  exact ⟨m4,s4,ap,exp,rateM.ge,rateS.ge,rateA.ge⟩

/-- The two successive powers in the segment proof give the exponent
used by the dissection width. -/
theorem segment_parameters_width (k : ℕ) :
    let m : ℕ := 16*(64*k)
    let s : ℕ := 40*(64*k)
    let K : ℕ := (base s)^m
    let C : ℕ := ((m*s*K)^32)^4
    let a : ℕ := 8*C^2*(64*k)
    width k = 2^(130*a) := by
  have power (x : ℕ) : (x^32)^4 = x^128 := (pow_mul x 32 4).symm
  simp only [width, base, power]

end Lax610153Proofs
