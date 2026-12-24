import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

namespace Lax610153Proofs

private theorem composition_sum (a B : ℕ) :
    a^B + (∑ j ∈ Finset.Icc 1 B, a^j * (2*a)^(B-j)) = (2*a)^B := by
  induction B with
  | zero => simp
  | succ B ih =>
    have split : Finset.Icc 1 (B+1) = insert (B+1) (Finset.Icc 1 B) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have absent : B+1 ∉ Finset.Icc 1 B := by simp
    have factor :
        (∑ j ∈ Finset.Icc 1 B, a^j * (2*a)^(B+1-j)) =
          (∑ j ∈ Finset.Icc 1 B, a^j * (2*a)^(B-j)) * (2*a) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      have exponent : B+1-j = B-j+1 := by
        have := (Finset.mem_Icc.mp hj).2
        omega
      rw [exponent, pow_succ, mul_assoc]
    rw [split, Finset.sum_insert absent, Nat.sub_self, pow_zero, mul_one, factor]
    calc
      a^(B+1) + (a^(B+1) + (∑ j ∈ Finset.Icc 1 B, a^j * (2*a)^(B-j)) * (2*a)) =
          (a^B + (∑ j ∈ Finset.Icc 1 B, a^j * (2*a)^(B-j))) * (2*a) := by
        simp only [pow_succ a B]
        ring
      _ = (2*a)^(B+1) := by rw [ih, pow_succ]

theorem composition_bound (a : ℕ) (ha : 1 ≤ a) (B : ℕ) :
    1 + (∑ j ∈ Finset.Icc 1 B, a^j * (2*a)^(B-j)) ≤ (2*a)^B := by
  rw [← composition_sum a B]
  apply Nat.add_le_add_right
  simpa only [one_pow] using (Nat.pow_le_pow_left ha B)

theorem transitions_power {n : ℕ} (large : 2 ≤ n) (W : ℕ) :
    (2*n^12)^W ≤ n^(13*W) := by
  calc
    (2*n^12)^W ≤ (n*n^12)^W := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ large) W
    _ = n^(13*W) := by rw [← pow_succ', pow_mul]

end Lax610153Proofs
