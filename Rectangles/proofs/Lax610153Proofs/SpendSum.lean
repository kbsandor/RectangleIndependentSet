import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring

namespace Lax610153Proofs
open scoped BigOperators

theorem spend_sum {m s g v : ℕ} (a b l : Fin m → ℕ)
    (le : ∀ i, b i ≤ a i + l i + 64 * g)
    (bound : s * (∑ i, l i) ≤ (2 * s + 5 * m) * v) :
    s * (∑ i, b i) ≤ s * (∑ i, a i) + (2 * s + 5 * m) * v + (s * m * 64) * g := by
  have total : (∑ i, b i) ≤ (∑ i, a i) + (∑ i, l i) + m * (64 * g) := by
    simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] using
      (Finset.sum_le_sum (s := Finset.univ) (fun i _ => le i))
  calc
    s * (∑ i, b i) ≤ s * ((∑ i, a i) + (∑ i, l i) + m * (64 * g)) :=
      Nat.mul_le_mul_left s total
    _ = s * (∑ i, a i) + s * (∑ i, l i) + (s * m * 64) * g := by ring
    _ ≤ s * (∑ i, a i) + (2 * s + 5 * m) * v + (s * m * 64) * g :=
      Nat.add_le_add_right (Nat.add_le_add_left bound _) _

theorem best_spent {m : ℕ} (hm : 0 < m) (a : Fin m → ℕ) :
    ∃ i, m * a i ≤ ∑ j, a j := by
  have total : (∑ j : Fin m, m * a j) ≤ ∑ _j : Fin m, ∑ k, a k := by
    rw [← Finset.mul_sum]
    simp
  have nonempty : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_le_of_sum_le nonempty total
  exact ⟨i, hi⟩

end Lax610153Proofs
