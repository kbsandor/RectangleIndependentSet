import Lax610153.SegmentTrees

/-!
---
title: The outstanding rim dissection bound
type: definition
---
Revised TeX lines 866–897. This is the geometric conclusion
needed by the segment-tree construction for a given budget.
The budget counts parent and child sides. The region may have
holes or several components. A point alone is not an interval.
-/
namespace Lax610153.Rim
open Lax610153.Definitions Lax610153.Regions Lax610153.Spines
open Lax610153.SegmentTrees

def misses (P : Region) (V : Set Region) :=
  {T ∈ V | ∀ e : Segment, ¬ points e ⊆ frontier P ∩ T}

/-- An intermediate target, for nonempty clipped slabs. -/
def RimBound (u g w : ℕ) :=
  ∀ (P : Region) (V : Set Region), IsRegion P → sides P ≤ u →
    V.Finite → V.Nonempty → (⋃ T ∈ V, T) = P → V.PairwiseDisjoint interior →
    (∀ T ∈ V, IsRegion T ∧ IsConnected (interior T) ∧ sides T ≤ u) →
    (misses P V).ncard ≤ g → RegionTree w P V

end Lax610153.Rim
