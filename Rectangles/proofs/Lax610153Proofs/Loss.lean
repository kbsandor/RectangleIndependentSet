import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Lax610153Proofs

open Finset

theorem absorb_loss (h C L : ℕ) (d P b : ℕ → ℕ) (hL : 2 * C ≤ L)
    (initial : P 0 ≤ C * b 0)
    (shrink : ∀ i, i + 1 < h → d (i + 1) * L ≤ d i)
    (update : ∀ i, i + 1 < h → P (i + 1) ≤ C * (P i + b (i + 1))) :
    (∑ i ∈ range h, d i * P i) ≤ 2 * C * (∑ i ∈ range h, d i * b i) := by
  have weightedInitial : d 0 * P 0 ≤ C * (d 0 * b 0) := by
    calc
      d 0 * P 0 ≤ d 0 * (C * b 0) := Nat.mul_le_mul_left _ initial
      _ = C * (d 0 * b 0) := by ac_rfl
  have oneStep (i : ℕ) (hi : i + 1 < h) :
      2 * (d (i + 1) * P (i + 1)) ≤
        d i * P i + 2 * C * (d (i + 1) * b (i + 1)) := by
    have weightedShrink : d (i + 1) * (2 * C) ≤ d i :=
      Nat.le_trans (Nat.mul_le_mul_left _ hL) (shrink i hi)
    calc
      2 * (d (i + 1) * P (i + 1)) ≤
          2 * (d (i + 1) * (C * (P i + b (i + 1)))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (update i hi))
      _ = (d (i + 1) * (2 * C)) * P i + 2 * C * (d (i + 1) * b (i + 1)) := by
        simp only [Nat.mul_add]
        congr 1 <;> ac_rfl
      _ ≤ d i * P i + 2 * C * (d (i + 1) * b (i + 1)) :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ weightedShrink) _
  -- Carry one extra copy of the last term to pay for the next step.
  have cumulative (k : ℕ) (hk : k < h) :
      (∑ i ∈ range (k + 1), d i * P i) + d k * P k ≤
        2 * C * (∑ i ∈ range (k + 1), d i * b i) := by
    induction k with
    | zero =>
        simp only [Nat.zero_add, Finset.sum_range_one, Nat.mul_assoc]
        omega
    | succ k ih =>
        have previous := ih (Nat.lt_of_succ_lt hk)
        have step := oneStep k hk
        change (∑ i ∈ range (k + 1 + 1), d i * P i) + d (k + 1) * P (k + 1) ≤
          2 * C * (∑ i ∈ range (k + 1 + 1), d i * b i)
        rw [Finset.sum_range_succ (fun i => d i * P i) (k + 1),
          Finset.sum_range_succ (fun i => d i * b i) (k + 1), Nat.mul_add]
        omega
  cases h with
  | zero => simp
  | succ k =>
      have bound := cumulative k (Nat.lt_succ_self k)
      exact Nat.le_trans (Nat.le_add_right _ _) bound

end Lax610153Proofs
