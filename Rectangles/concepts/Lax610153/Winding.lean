import Lax610153.BoundaryTime
import Lax610153.GridNetwork

/-!
---
title: Boundary separation and the winding walk
type: definition
---
Separation is measured directly by distinct corner times on the two
open arcs of a simple closed traversal. Either a free path suffices,
or both approaches to the middle walk lie in the prescribed set.
-/
noncomputable section
namespace Lax610153.Winding
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.BoundaryTime
open Lax610153.Spines Lax610153.GridNetwork Lax610153.Guides Lax610153.LinkChains

def balanced (P : Region) (p q : Point) :=
  p ∈ frontier P ∧ q ∈ frontier P ∧ p ≠ q ∧
  ∃ (γ : ℝ → Point) (t : Point → ℝ) (D : Finset ℝ),
    ContinuousOn γ (Set.Icc 0 1) ∧ γ 0 = γ 1 ∧ Set.InjOn γ (Set.Ico 0 1) ∧
    γ '' Set.Icc 0 1 = frontier P ∧
    (∀ z ∈ frontier P, t z ∈ Set.Ico 0 1 ∧ γ (t z) = z) ∧
    (∀ u, u ∈ D ↔ ∃ z ∈ corners P, t z.1 = u) ∧
    sides P ≤ 16 * betweenCount D (t p) (t q) ∧ sides P ≤ 16 * outsideCount D (t p) (t q)

def middle {n : ℕ} (P : Region) (V X : Family n) (Q : Fin n → Box ℝ)
    (S : Fin n → Segment) (T : Family n) (k : ℕ) (p q : Point) :=
  let M := freePart P X Q ∩ marked P V Q
  ∃ m ≤ (k+3)^2+1, ∃ x, boundedWalk S T P (marked P V Q) m x ∧ x 0 ≠ x m ∧
    x 0 ∈ M ∧ x m ∈ M ∧ reaches M 4 p (x 0) ∧ reaches M 4 q (x m) ∧
    ¬ reaches (freePart P X Q) 10 p q

end Lax610153.Winding
