import Lax610153Proofs.Tabulation

namespace Lax610153Proofs

open Finset Lax610153.DynamicProgram Lax610153.Definitions Lax610153.Tabulation

variable {n : ℕ} (D : Descriptions n)

private theorem mem_compress {X : Family n} {j : ℕ} :
    (X, j) ∈ compress D ↔ X ∈ states D ∧ j = cost D X := by
  rw [compress, mem_image]
  constructor
  · rintro ⟨Y, hY, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨hY, rfl⟩
  · rintro ⟨hX, rfl⟩
    exact ⟨X, hX, rfl⟩

private theorem states_compress : states (compress D) = states D := by
  ext X
  rw [mem_states (compress D)]
  constructor
  · rintro ⟨⟨j, hj⟩, _⟩
    exact ((mem_compress D).mp hj).1
  · intro hX
    exact ⟨⟨cost D X, (mem_compress D).mpr ⟨hX, rfl⟩⟩, ((mem_states D).mp hX).2⟩

private theorem cost_compress {X : Family n} (hX : X ∈ states D) :
    cost (compress D) X = cost D X := by
  have h := (mem_compress D).mpr ⟨hX, rfl⟩
  exact ((mem_compress D).mp (cost_minimum (compress D) h).1).2

variable (W : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (w : Fin n → ℚ)

private theorem transitions_compress (X : Family n) :
    transitions (compress D) W G X = transitions D W G X := by
  ext C
  simp only [mem_transitions, states_compress]
  by_cases hSub : C ⊆ states D
  · have hSum : (∑ Y ∈ C, cost (compress D) Y) = ∑ Y ∈ C, cost D Y :=
      sum_congr rfl fun Y hY => cost_compress D (hSub hY)
    simp [Admissible, hSub, hSum]
  · simp [hSub]

private theorem solve_compress (X : Family n) :
    solve (compress D) W G w X = solve D W G w X := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    rw [solve_eq (compress D) W G w X, solve_eq D W G w X]
    unfold choices
    rw [transitions_compress]
    apply congrArg (best w)
    apply congrArg (fun F : Finset (Family n) => X.image (fun i => ({i} : Family n)) ∪ F)
    apply Finset.image_congr
    intro C hC
    apply Finset.biUnion_congr rfl
    intro Y hY
    exact ih Y (((mem_transitions D W G).mp hC).2.2.1 Y hY)

theorem run_compress : run (compress D) W G w = run D W G w := by
  rw [run_eq_answer (compress D) W G w, run_eq_answer D W G w]
  unfold answer
  split
  · rfl
  · exact solve_compress D W G w univ


end Lax610153Proofs
