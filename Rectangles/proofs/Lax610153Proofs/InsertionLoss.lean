import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic

open scoped BigOperators

namespace Lax610153Proofs

/-- Each item is omitted at at most two indices, even when the two choices coincide. -/
theorem insertion_loss {ι : Type} {m : ℕ} (A : Finset ι) (L R : ι → Fin m) :
    (∑ j : Fin m, (A.filter (fun i => L i = j ∨ R i = j)).card) ≤ 2 * A.card := by
  classical
  have hcount (choice : ι → Fin m) :
      (∑ j : Fin m, (A.filter (fun i => choice i = j)).card) = A.card := by
    simpa using Finset.sum_card_fiberwise_eq_card_filter A Finset.univ choice
  calc
    _ ≤ ∑ j : Fin m, ((A.filter (fun i => L i = j)).card +
        (A.filter (fun i => R i = j)).card) := by
      apply Finset.sum_le_sum
      intro j _
      rw [Finset.filter_or]
      exact Finset.card_union_le _ _
    _ = A.card + A.card := by rw [Finset.sum_add_distrib, hcount L, hcount R]
    _ = 2 * A.card := by omega

/-- Choices maximizing the two scores can be made simultaneously with the
two-omission bound. -/
theorem maximizing_omission {ι : Type} {m : ℕ} (hm : 0 < m) (A : Finset ι)
    (f g : ι → Fin m → ℕ) :
    ∃ L R : ι → Fin m, (∀ i j, f i j ≤ f i (L i) ∧ g i j ≤ g i (R i)) ∧
      (∑ j : Fin m, (A.filter (fun i => L i = j ∨ R i = j)).card) ≤ 2 * A.card := by
  have huniv : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hmax (score : ι → Fin m → ℕ) (i : ι) : ∃ j, ∀ k, score i k ≤ score i j := by
    obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (score i) huniv
    exact ⟨j, fun k => hj k (Finset.mem_univ k)⟩
  let L (i : ι) := (hmax f i).choose
  let R (i : ι) := (hmax g i).choose
  exact ⟨L, R, fun i j => ⟨(hmax f i).choose_spec j, (hmax g i).choose_spec j⟩,
    insertion_loss A L R⟩

end Lax610153Proofs
