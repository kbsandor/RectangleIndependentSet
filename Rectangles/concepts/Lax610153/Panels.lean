import Lax610153.Orders

/-!
---
title: Geometric unions of grouped tiles
type: definition
---
Keep each exceptional tile separately. For every connected group of
remaining tiles joined at mixed corners, take the union of the closed
rectangles in that group. The ports and supported arms are further data.
-/

namespace Lax610153.Panels
open Lax610153.Definitions Lax610153.Extensions Lax610153.Regions
open Lax610153.Groups Lax610153.Sectors Lax610153.Mixed

def blocks (F : Finset Cell) (L : Cell → Labels) (G : Set Cell) : Set (Set Cell) :=
  chains G (Join L) ∪ (fun R => {R}) '' ((F : Set Cell) \ G)

def area (C : Set Cell) : Region := ⋃ R ∈ C, boxSet R

structure Grouping (B : Cell) (W : Region) (F : Finset Cell)
    (U : Set (Set Cell)) : Prop where
  finite : U.Finite
  nonempty : ∀ C ∈ U, C.Nonempty
  partition : ⋃₀ U = (F : Set Cell)
  distinct : U.PairwiseDisjoint id
  region : ∀ C ∈ U, IsRegion (area C)
  inside : ∀ C ∈ U, area C ⊆ boxSet B
  cover : ∀ p ∈ boxSet B, ∃ C ∈ U, p ∈ area C
  disjoint : U.PairwiseDisjoint (fun C => interior (area C))
  boundary : ∀ C ∈ U, frontier (area C) ⊆ W
  connected : ∀ C ∈ U, IsConnected (area C)

end Lax610153.Panels
