import Lax610153.Shortcuts

/-!
---
title: Simple arcs and protected passages
type: definition
---
The trace includes the starting point, even for an empty chain.
A protected passage uses only the original link and the perimeters
of the selected shells. Every point of the original link outside
the open protected shells is retained.
-/
noncomputable section
namespace Lax610153.Detours
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking
open Lax610153.LinkChains Lax610153.Shortcuts
open scoped Classical

def arc (p q : Point) (m : ℕ) (K : Region) : Prop :=
  ∃ l ≤ m, ∃ x, axisChain Set.univ l x ∧ simpleChain l x ∧ x 0 = p ∧ x l = q ∧
    insert p (trace l x) = K

variable {n : ℕ} (V : Family n) (Q : Fin n → Box ℝ)

def through (p q : Point) :=
  V.filter fun i => (Set.uIcc p q ∩ boxSet (Q i)).Nonempty ∧ p ∉ boxSet (Q i) ∧ q ∉ boxSet (Q i)

def protects (p q : Point) (K : Region) : Prop :=
  K ⊆ Set.uIcc p q ∪ ⋃ i ∈ V, frontier (boxSet (Q i)) ∧
  (∀ i ∈ V, Disjoint K (interior (boxSet (Q i)))) ∧
  ∀ z ∈ Set.uIcc p q, (∀ i ∈ V, z ∉ interior (boxSet (Q i))) → z ∈ K

def charges (U : Family n) (Z : Region) : Prop :=
  ∀ i ∈ U, (Z ∩ boxSet (Q i)).Nonempty

end Lax610153.Detours
