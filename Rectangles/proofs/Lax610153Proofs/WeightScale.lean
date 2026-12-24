import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

namespace Lax610153Proofs

private theorem le_log2_power (a : ℕ) : a ≤ 2^(a.log2+1) := by
  by_cases zero : a = 0
  · simp [zero]
  · exact ((Nat.log2_lt zero).mp (Nat.lt_succ_self _)).le

/-- The product of the denominators clears even signed rational weights.
The same integer scaling works for all subfamilies and satisfies a bound
in terms of the denominator and numerator bit lengths. -/
theorem weight_scale {n : ℕ} (v : Fin n → ℚ) :
    ∃ (M : ℕ) (w : Fin n → ℤ), M = ∏ i, (v i).den ∧
      0 < M ∧ M ≤ 2^(∑ i, ((v i).den.log2+1)) ∧
      (∀ i, (M:ℚ) * v i = (w i:ℚ)) ∧
      ∀ S : Finset (Fin n),
        (M:ℚ) * (∑ i ∈ S, v i) = ((∑ i ∈ S, w i : ℤ):ℚ) ∧
        (∑ i ∈ S, w i).natAbs ≤
          S.card * 2^(∑ i, ((v i).den.log2+1 + ((v i).num.natAbs.log2+1))) := by
  let M : ℕ := ∏ i, (v i).den
  let D (i : Fin n) : ℕ := ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, (v j).den
  let w (i : Fin n) : ℤ := (D i:ℤ) * (v i).num
  let denBits (i : Fin n) := (v i).den.log2+1
  let numBits (i : Fin n) := (v i).num.natAbs.log2+1
  have factor (i : Fin n) : D i * (v i).den = M :=
    Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  have positive : 0 < M := Finset.prod_pos (fun i _ => (v i).den_pos)
  have bound : M ≤ 2^(∑ i, denBits i) := by
    calc
      M ≤ ∏ i, (2:ℕ)^(denBits i) := Finset.prod_le_prod' (fun i _ => le_log2_power (v i).den)
      _ = _ := Finset.prod_pow_eq_pow_sum _ _ _
  have scaled (i : Fin n) : (M:ℚ) * v i = (w i:ℚ) := by
    have nonzero : ((v i).den:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (v i).den_ne_zero
    have cancel : ((v i).den:ℚ) * v i = ((v i).num:ℚ) := by
      calc
        _ = ((v i).den:ℚ) * (((v i).num:ℚ) / ((v i).den:ℚ)) :=
          congrArg (fun q : ℚ => ((v i).den:ℚ) * q) (Rat.num_div_den (v i)).symm
        _ = _ := by rw [mul_comm, div_mul_cancel₀ _ nonzero]
    rw [← factor i, Nat.cast_mul, mul_assoc, cancel]
    simp [w]
  have each (i : Fin n) : (w i).natAbs ≤ 2^(∑ j, (denBits j + numBits j)) := by
    have sub : D i ≤ M := by
      calc
        D i = D i * 1 := (Nat.mul_one _).symm
        _ ≤ D i * (v i).den := Nat.mul_le_mul_left _ (v i).den_pos
        _ = M := factor i
    have num_le : numBits i ≤ ∑ j, numBits j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (numBits j)) (Finset.mem_univ i)
    have num_bound : (v i).num.natAbs ≤ 2^(∑ j, numBits j) :=
      (le_log2_power (v i).num.natAbs).trans (Nat.pow_le_pow_right (by decide) num_le)
    calc
      (w i).natAbs = D i * (v i).num.natAbs := by simp [w, Int.natAbs_mul]
      _ ≤ (2^(∑ j, denBits j)) * (2^(∑ j, numBits j)) :=
        Nat.mul_le_mul (sub.trans bound) num_bound
      _ = _ := by rw [← pow_add, ← Finset.sum_add_distrib]
  refine ⟨M,w,rfl,positive,bound,scaled,?_⟩
  intro S
  constructor
  · rw [Finset.mul_sum, Int.cast_sum]
    exact Finset.sum_congr rfl (fun i _ => scaled i)
  · calc
      (∑ i ∈ S, w i).natAbs ≤ ∑ i ∈ S, (w i).natAbs := Int.natAbs_sum_le S w
      _ ≤ ∑ _i ∈ S, (2:ℕ)^(∑ j, (denBits j + numBits j)) := Finset.sum_le_sum (fun i _ => each i)
      _ = _ := by simp [denBits, numBits]

end Lax610153Proofs
