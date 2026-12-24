import Lax610153.Schedules

/-!
---
title: Cuts by at most two straight segments
type: definition
---
Each closed segment covers a piece of the cut. All of its relative
interior belongs to the cut. This allows open or closed ends.
The free bound counts even the endpoints of the closed segments.
-/
namespace Lax610153.Pieces
open Lax610153.Definitions Lax610153.Spines Lax610153.Extensions
open Lax610153.Patterns Lax610153.Sweeps Lax610153.Shapes Lax610153.Sectors

def Covers (K : Region) (A : Finset Segment) : Prop :=
  (∀ z ∈ K, ∃ s ∈ A, z ∈ points s) ∧
  ∀ s ∈ A, ∀ t ∈ Set.Ioo s.lo s.hi, along s t ∈ K

def small (K : Region) : Prop := ∃ A : Finset Segment, A.card ≤ 2 ∧ Covers K A

def crossCut (v : Bool) (l r b t s : ℝ) : Region :=
  {z | coord z v ∈ Set.Ioo l r ∧ coord z (!v) = s ∧ s ∈ Set.Ioo b t}

def moving (o : Point) (a : Dir) (l r : Point) (f : ℝ ≃o ℝ) (t : ℝ) : Region :=
  chart o a ⁻¹' cut l r (window l r f t)

end Lax610153.Pieces
