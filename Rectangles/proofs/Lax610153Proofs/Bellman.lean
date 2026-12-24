import Lax610153Proofs.Finite

namespace Lax610153Proofs
open Finset Lax610153.Definitions Lax610153.DynamicProgram Lax263307.WeightedIndependentSet

variable {n : ℕ} (D : Descriptions n) (W : ℕ) (G : SimpleGraph (Fin n))
  [DecidableRel G.Adj] (w : Fin n → ℚ)

/-- The numerical recurrence in Section 3, including attainment. -/
theorem bellman (X : Family n) (hx : X.Nonempty) :
    let A := fun Y => weight w (solve D W G w Y)
    IsGreatest ((↑(X.image w) : Set ℚ) ∪
      ↑((transitions D W G X).image (fun C => ∑ Y ∈ C, A Y))) (A X) := by
  dsimp only
  constructor
  · have hn : (choices D W G X (solve D W G w)).Nonempty :=
      (hx.image (fun i => ({i} : Family n))).mono subset_union_left
    have mem : solve D W G w X ∈ choices D W G X (solve D W G w) := by
      rw [solve_eq D W G w X]
      exact (best_spec w hn).1
    rcases Finset.mem_union.mp mem with h | h
    · obtain ⟨i, hi, he⟩ := Finset.mem_image.mp h
      left
      exact mem_image.mpr ⟨i, hi, by rw [← he, weight, sum_singleton]⟩
    · obtain ⟨C, hc, he⟩ := Finset.mem_image.mp h
      right
      have hd : (C : Set (Family n)).PairwiseDisjoint (solve D W G w) := by
        intro Y hy Z hz ne
        have pair := ((mem_transitions D W G).mp hc).2.2.2.1
        exact (pair hy hz ne).1.mono (solve_sound D W G w Y).1 (solve_sound D W G w Z).1
      refine mem_image.mpr ⟨C, hc, ?_⟩
      rw [← he]
      exact (sum_biUnion (f := w) hd).symm
  · rintro _ (h | h)
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      simpa only [weight, sum_singleton] using solve_singleton D W G w hi
    · obtain ⟨C, hc, rfl⟩ := Finset.mem_image.mp h
      exact solve_children D W G w hc

end Lax610153Proofs
