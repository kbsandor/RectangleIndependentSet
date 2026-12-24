import Lax610153Proofs.Budget
import Lax610153Proofs.Finite

namespace Lax610153Proofs
open Finset Lax610153.Definitions Lax610153.DynamicProgram Lax610153.Tabulation

variable {n : ℕ} (D : Descriptions n) (W : ℕ) (G : SimpleGraph (Fin n))
  [DecidableRel G.Adj] (w : Fin n → ℚ)

private theorem entry_correct (X : Family n) (T : Table n)
    (earlier : ∀ Y ∈ states D, Y ⊂ X → lookup T Y = solve D W G w Y) :
    entry D W G w T X = solve D W G w X := by
  rw [solve_eq, entry]
  rw [budget_transitions]
  unfold choices
  apply congrArg (best w)
  apply congrArg (fun F : Finset (Family n) => X.image (fun i => ({i} : Family n)) ∪ F)
  apply Finset.image_congr
  intro C hc
  obtain ⟨sub, _, proper, _⟩ := (mem_transitions D W G).mp hc
  apply Finset.biUnion_congr rfl
  exact fun Y hy => earlier Y (sub hy) (proper Y hy)

private theorem lookup_spec (T : Table n) (k : ℕ)
    (h : ∀ X S, (X, S) ∈ T ↔ X ∈ states D ∧ X.card ≤ k ∧ S = solve D W G w X)
    (Y : Family n) (hy : Y ∈ states D) (size : Y.card ≤ k) :
    lookup T Y = solve D W G w Y := by
  ext i
  constructor
  · intro hi
    obtain ⟨⟨X, S⟩, hpFilter, hiS⟩ := mem_biUnion.mp hi
    obtain ⟨hp, he⟩ := mem_filter.mp hpFilter
    change X = Y at he
    subst Y
    obtain ⟨_, _, rfl⟩ := (h X S).mp hp
    exact hiS
  · intro hi
    exact mem_biUnion.mpr ⟨(Y, solve D W G w Y),
      mem_filter.mpr ⟨(h Y _).mpr ⟨hy, size, rfl⟩, rfl⟩, hi⟩

/-- After layer k, each nonempty state of size at most k occurs with
exactly its recursively specified solution. -/
theorem table_spec (k : ℕ) (X S : Family n) :
    (X, S) ∈ table D W G w k ↔ X ∈ states D ∧ X.card ≤ k ∧ S = solve D W G w X := by
  induction k generalizing X S with
  | zero =>
    simp only [table, Finset.notMem_empty, false_iff]
    rintro ⟨hx, hsize, _⟩
    exact ((mem_states D).mp hx).2 (card_eq_zero.mp (Nat.eq_zero_of_le_zero hsize))
  | succ k ih =>
    have step (Y : Family n) (hy : Y.card = k + 1) :
        entry D W G w (table D W G w k) Y = solve D W G w Y := by
      apply entry_correct
      intro Z hz sub
      have := Finset.card_lt_card sub
      exact lookup_spec D W G w _ k ih Z hz (by omega)
    rw [table]
    rw [mem_union, ih]
    constructor
    · rintro (⟨hx, hsize, hs⟩ | h)
      · exact ⟨hx, hsize.trans (Nat.le_succ k), hs⟩
      obtain ⟨Y, hy, e⟩ := mem_image.mp h
      obtain ⟨hy, hsize⟩ := mem_filter.mp hy
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ⟨hy, hsize.le, step Y hsize⟩
    · rintro ⟨hx, hsize, rfl⟩
      rcases Nat.eq_or_lt_of_le hsize with h | h
      · exact Or.inr (mem_image.mpr ⟨X, mem_filter.mpr ⟨hx, h⟩,
          Prod.ext rfl (step X h)⟩)
      · exact Or.inl ⟨hx, Nat.le_of_lt_succ h, rfl⟩

/-- The budget-aware, bottom-up program returns the very same indices
as the mathematical recurrence, even for an arbitrary description table. -/
theorem run_eq_answer : run D W G w = answer D W G w := by
  unfold run answer
  split
  · rfl
  apply entry_correct
  intro Y hy sub
  have hsize := Finset.card_lt_card sub
  rw [Finset.card_univ, Fintype.card_fin] at hsize
  exact lookup_spec D W G w _ _ (table_spec D W G w (n-1)) Y hy (by omega)

end Lax610153Proofs
