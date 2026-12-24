import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Lax610153Proofs

open Finset

private theorem sum_two_pow_add_one (n : ℕ) :
    (∑ i ∈ range n, 2 ^ i) + 1 = (2 : ℕ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [sum_range_succ, pow_succ]
      omega

private theorem sum_two_pow_le (j : ℕ) :
    (∑ i ∈ range (j + 1), 2 ^ i) ≤ 2 * (2 : ℕ) ^ j := by
  have heq := sum_two_pow_add_one (j + 1)
  rw [pow_succ] at heq
  omega

/-- Some residue class of scales charges at most twice the budget divided by the modulus. -/
theorem choose_scales (h a M : ℕ) (ha : 0 < a) (spines : ℕ → ℕ)
    (charge : (∑ j ∈ range h, 2 ^ j * spines j) ≤ M) :
    ∃ r ∈ range a, a * (∑ i ∈ (range h).filter (fun i => i % a = r),
        2 ^ i * (∑ j ∈ (range h).filter (fun j => i ≤ j), spines j)) ≤ 2 * M := by
  let cost (i : ℕ) := 2 ^ i * (∑ j ∈ (range h).filter (fun j => i ≤ j), spines j)
  let bucket (r : ℕ) := ∑ i ∈ (range h).filter (fun i => i % a = r), cost i
  have total : (∑ i ∈ range h, cost i) ≤ 2 * (∑ j ∈ range h, 2 ^ j * spines j) := by
    simp only [cost, Finset.mul_sum, Finset.sum_filter, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro j hj
    rw [← Finset.sum_filter (fun i : ℕ => i ≤ j)]
    have indices : (range h).filter (fun i => i ≤ j) = range (j + 1) := by
      ext i
      simp only [mem_filter, mem_range] at hj ⊢
      omega
    rw [indices, ← Finset.sum_mul, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (sum_two_pow_le j)
  have partition : (∑ r ∈ range a, bucket r) = ∑ i ∈ range h, cost i := by
    exact Finset.sum_fiberwise_of_maps_to (s := range h) (t := range a)
      (g := fun i => i % a) (fun i _ => mem_range.mpr (Nat.mod_lt i ha)) cost
  have budget : (∑ r ∈ range a, bucket r) ≤ 2 * M := by
    rw [partition]
    exact le_trans total (Nat.mul_le_mul_left 2 charge)
  change ∃ r ∈ range a, a * bucket r ≤ 2 * M
  by_contra no_bucket
  have average : (∑ _r ∈ range a, (2 * M + 1)) ≤ ∑ r ∈ range a, a * bucket r := by
    apply Finset.sum_le_sum
    intro r hr
    exact Nat.lt_of_not_ge (fun bound => no_bucket ⟨r, hr, bound⟩)
  rw [Finset.sum_const, Finset.card_range, Nat.nsmul_eq_mul, ← Finset.mul_sum] at average
  have strict : a * (2 * M) < a * (2 * M + 1) :=
    Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) ha
  exact Nat.not_lt_of_ge (le_trans average (Nat.mul_le_mul_left a budget)) strict

end Lax610153Proofs
