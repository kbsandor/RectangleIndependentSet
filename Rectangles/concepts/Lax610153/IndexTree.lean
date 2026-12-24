import Lax610153.SegmentTrees
import Lax610153.GridIndex

/-!
---
title: A common grid for the representative dissection
type: definition
---
This is RegionTree with explicit cell sets for the regions.
The grid may be refined to include all shell and disk coordinates.
-/
noncomputable section
namespace Lax610153.IndexTree
open Lax610153.Definitions Lax610153.Regions Lax610153.CellGrid Lax610153.GridIndex

inductive GridTree (f g : ℤ → ℝ) (U : Region → Finset Site)
    (k : ℕ) : Region → Set Region → Prop
  | leaf (P : Region) (reg : IsRegion P) (budget : sides P ≤ k)
      (grid : mosaic f g (U P) = P) : GridTree f g U k P {P}
  | split (P : Region) (children : Finset Region) (V : Region → Set Region)
      (reg : IsRegion P) (ne : children.Nonempty)
      (cover : (⋃ Q ∈ children, Q) = P)
      (apart : (children : Set Region).PairwiseDisjoint interior)
      (budget : sides P + (∑ Q ∈ children, sides Q) ≤ k)
      (grid : mosaic f g (U P) = P)
      (below : ∀ Q ∈ children, GridTree f g U k Q (V Q)) :
      GridTree f g U k P (⋃ Q ∈ children, V Q)

def skeleton {ι : Type} (J : Finset ι) (Y : ι → Finset Site) (p q : Site) :=
  ∃ i ∈ J, edge (Y i) p q

def allShort (G : Site → Site → Prop) (fixed : Site → Prop) (label : Site → Color) :=
  ∀ p q, joined G fixed p q → near (label p) (label q)

end Lax610153.IndexTree
