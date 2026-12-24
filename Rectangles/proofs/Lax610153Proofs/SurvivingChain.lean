import Lax610153.WindowTests
import Lax610153Proofs.ConsecutiveJumps

namespace Lax610153Proofs
open Lax610153.Availability Lax610153.Deletions Lax610153.WindowTests
open Lax610153.Traversals Lax610153.Readings Lax610153.Walks Lax610153.TimeRanges
open Lax610153.Orientation
open scoped Classical

variable {m s : ℕ} {α : Type} [Fintype α]
variable {F E : Lax610153.Walks.System} {U : Systems m} {w : Tick → Fin m}
variable {name : Fin m → Edge → α} {ret : Fin m → Edge → Option ℤ}
variable {c : Lax610153.Deletions.Choice m s (Alphabet s α)} {v : Fin m}
variable {a : ℕ → Tick} {n : ℕ}

/-- The actual new traversals of a surviving trace give safe consecutive
readings in the graph before marking and block deletion. -/
theorem surviving_chain (dis : ∀ x y z, F x y → (E y z ∨ E z y) → False)
    (go : follows (inserted F E U w (checked s (readings F E U w) name ret) c v) n a) :
    let V := (Finset.range n).filter (newAt E a)
    ∃ b : ℕ → Edge,
      (∀ i < V.card, safe (readings F E U w) name ret c v (b i)) ∧
      (∀ i, i + 1 < V.card → readings F E U w v (b i) (b (i + 1))) ∧
      ∃ idx : ℕ → ℕ, (∀ i < V.card, idx i ∈ V) ∧
        (∀ i j, i < j → j < V.card → idx i < idx j) ∧
        (∀ j ∈ V, ∃ i < V.card, idx i = j) ∧
        ∀ i < V.card, b i = (a (idx i),other (a (idx i + 1))) := by
  intro V
  have step (i : ℕ) (hi : i < n) :
      prior F E U w v (a i) (other (a (i + 1))) ∧
      (newAt E a i ↔ newly E w v (a i) (other (a (i + 1)))) ∧
      (newAt E a i → safe (readings F E U w) name ret c v (a i, other (a (i + 1)))) := by
    rcases go i hi with oldStep | forward | reverse
    · have none : ¬newAt E a i := by
        obtain ⟨x, _, hx, _, _⟩ := oldStep
        exact fun hit => dis x _ _ hx hit
      refine ⟨Or.inl oldStep, ⟨fun hit => (none hit).elim, ?_⟩, fun hit => (none hit).elim⟩
      rintro (fwd | rev)
      · exact Or.inl fwd.1
      · exact Or.inr rev.1
    · have keptForward : kept E w v (a i) (other (a (i + 1))) :=
        ⟨forward.1, forward.2.1, forward.2.2.1⟩
      exact ⟨Or.inr (Or.inl keptForward),
        ⟨fun _ => Or.inl keptForward, fun _ => Or.inl forward.1⟩,
        fun _ => Or.inl forward.2.2.2.1⟩
    · have keptReverse : kept E w v (other (a (i + 1))) (a i) :=
        ⟨reverse.1, reverse.2.1, reverse.2.2.1⟩
      exact ⟨Or.inr (Or.inr keptReverse),
        ⟨fun _ => Or.inr keptReverse, fun _ => Or.inr reverse.1⟩,
        fun _ => Or.inr reverse.2.2.2.1⟩
  have trace : follows (prior F E U w v) n a := fun i hi => (step i hi).1
  have same : ((Finset.range n).filter (fun i => newly E w v (a i) (other (a (i + 1))))) = V := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, V]
    exact and_congr_right (fun hi => (step i hi).2.1.symm)
  have listed := traversal_list (E := newly E w v) trace
  dsimp only at listed
  rw [same] at listed
  obtain ⟨idx, inside, order, complete, jumpNext⟩ := listed
  let b (i : ℕ) : Edge := (a (idx i), other (a (idx i + 1)))
  refine ⟨b, ?_, jumpNext, idx, inside, order, complete, fun _ _ => rfl⟩
  · intro i hi
    have loc : idx i < n ∧ newAt E a (idx i) := by
      simpa only [V, Finset.mem_filter, Finset.mem_range] using inside i hi
    exact (step (idx i) loc.1).2.2 loc.2

end Lax610153Proofs
