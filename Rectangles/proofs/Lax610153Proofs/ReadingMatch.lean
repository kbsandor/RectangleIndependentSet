import Lax610153.WindowTests
import Lax610153Proofs.TraversalJump
import Lax610153Proofs.Subpairing

namespace Lax610153Proofs
open Lax610153.TimeRanges Lax610153.Walks Lax610153.Copies Lax610153.Availability
open Lax610153.Traversals Lax610153.WindowTests

/-- Filtering new pairs preserves matching, and the reverse readings give a
partial bijection on new traversals. -/
theorem prior_match {m : ℕ} {F E P : Lax610153.Walks.System} {U : Systems m}
    (common : Paired (joined F P E)) (pairs : ∀ v, Paired (U v))
    (sub : ∀ v x y, U v x y → P x y) (w : Tick → Fin m) (v : Fin m) :
    Paired (prior F E U w v) ∧ Paired (newly E w v) ∧
      (∀ x y, newly E w v x y → prior F E U w v x y) ∧
      (∀ x y, prior F E U w v x y → joined F P E x y) ∧
      PartialMatching (readings F E U w v) := by
  obtain ⟨pairedPrior, priorSubset⟩ := joined_sub (K := kept E w v)
    common (pairs v) (sub v) (fun _ _ h => h.1)
  have newSubset (x y : Tick) (h : newly E w v x y) : prior F E U w v x y := Or.inr h
  have pairedNew : Paired (newly E w v) :=
    ⟨fun _ _ h => h.symm,
      ⟨fun x y z h k => pairedPrior.matching.1 x y z (newSubset x y h) (newSubset x z k),
        fun x y z h k => pairedPrior.matching.2 x y z (newSubset y x h) (newSubset z x k)⟩,
      fun x h => pairedPrior.different x (newSubset x x h)⟩
  exact ⟨pairedPrior, pairedNew, newSubset, priorSubset,
    jump_matching pairedPrior pairedNew newSubset⟩

/-- Removing the kept new pairs leaves precisely the transported old pairs. -/
theorem old_prior {m : ℕ} {F E : Lax610153.Walks.System}
    (dis : ∀ x y z, F x y → (E y z ∨ E z y) → False)
    (U : Systems m) (w : Tick → Fin m) (v : Fin m) :
    old (prior F E U w v) (newly E w v) = moved F (U v) := by
  funext x y
  apply propext
  change (moved F (U v) x y ∨ newly E w v x y) ∧ ¬newly E w v x y ↔ moved F (U v) x y
  constructor
  · rintro ⟨h, noNew⟩
    exact h.resolve_right noNew
  · intro movedEdge
    refine ⟨Or.inl movedEdge, ?_⟩
    obtain ⟨a, _, ax, _, _⟩ := movedEdge
    rintro (xy | yx)
    · exact dis a x y ax (Or.inl xy.1)
    · exact dis a x y ax (Or.inr yx.1)

end Lax610153Proofs
