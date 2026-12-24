import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators

namespace Lax610153Proofs

/-- Each panel with more than two mixed corners contributes at least one
    to the total excess over two mixed corners per panel. -/
theorem mixed_excess {ι : Type} (R : Finset ι) (m : ι → ℕ) {b e : ℕ}
    (count : R.card + b = e + 1) (mixed : ∑ i ∈ R, m i = 2 * e)
    (lower : ∀ i ∈ R, 2 ≤ m i) :
    (∑ i ∈ R, (m i - 2)) + 2 = 2 * b ∧
      (R.filter (fun i => 2 < m i)).card + 2 ≤ 2 * b := by
  have sumWithTwo : (∑ i ∈ R, (m i - 2)) + R.card * 2 = 2 * e := by
    calc
      (∑ i ∈ R, (m i - 2)) + R.card * 2 = ∑ i ∈ R, (m i - 2 + 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_const_nat (fun _ _ => rfl)]
      _ = ∑ i ∈ R, m i := Finset.sum_congr rfl fun i hi =>
        Nat.sub_add_cancel (lower i hi)
      _ = 2 * e := mixed
  have excess : (∑ i ∈ R, (m i - 2)) + 2 = 2 * b := by omega
  have filteredCard : (R.filter (fun i => 2 < m i)).card ≤ ∑ i ∈ R, (m i - 2) := by
    calc
      (R.filter (fun i => 2 < m i)).card = ∑ _i ∈ R.filter (fun i => 2 < m i), 1 :=
        Finset.card_eq_sum_ones _
      _ ≤ ∑ i ∈ R.filter (fun i => 2 < m i), (m i - 2) := by
        apply Finset.sum_le_sum
        intro i hi
        have hm := (Finset.mem_filter.mp hi).2
        omega
      _ ≤ ∑ i ∈ R, (m i - 2) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  exact ⟨excess, by omega⟩

/-- The sector count and the extension endpoint count imply the panel count. -/
theorem tiling_count {r e b n : ℕ} (sectors : 4 * r = 4 + 2 * e + 4 * n)
    (ends : e = 2 * b + 2 * n) : r + b = e + 1 := by
  omega

end Lax610153Proofs
