import Lax610153.ItineraryWindows

/-!
---
title: Interval maps of paired and transferred copies
type: definition
---
Index a partial bijection by its departure intervals. Composition
overlays the arrival intervals with the next departure intervals.
The same representation allows isolated points and open endpoints.
-/
namespace Lax610153.BandMaps
open Lax610153.TimeRanges Lax610153.Bands Lax610153.Walks Lax610153.Copies
open Lax610153.ItineraryWindows

def dom (P : Walks.System) := {x | ∃ y, P x y}
def compose (P Q : Walks.System) : Walks.System := fun x y => ∃ z, P x z ∧ Q z y

structure MapOn (P : Walks.System) (I : Set Tick) : Prop where
  localMap : LocalMap I (mate P)
  source : I ⊆ dom P

def Cost (P : Walks.System) (z : ℕ) :=
  PartialMatching P ∧ ∃ F : Set (Set Tick), Split (dom P) F ∧ F.ncard ≤ z ∧
    ∀ I ∈ F, MapOn P I

def domainCost (P : Walks.System) (z : ℕ) :=
  ∃ F : Set (Set Tick), F.Finite ∧ F.ncard ≤ z ∧ (∀ I ∈ F, Band I) ∧ ⋃₀ F = dom P

end Lax610153.BandMaps
