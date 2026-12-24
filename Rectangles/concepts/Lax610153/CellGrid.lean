import Lax610153.Regions
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod

/-!
---
title: Cells and turns on a common orthogonal grid
type: definition
---
Cell coordinates are the indices of the lower left corner. Two cells
are adjacent when they share a side of positive length. Four occupied
cells at one vertex give one filled square of the cell adjacency graph.
Axes may have arbitrary spacings.
-/
namespace Lax610153.CellGrid
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking

abbrev Site := ℤ × ℤ

def east (p : Site) : Site := (p.1+1,p.2)
def north (p : Site) : Site := (p.1,p.2+1)

def neighbor (p q : Site) := east p = q ∨ north p = q ∨ east q = p ∨ north q = p

def linked (W : Finset Site) :=
  ∀ T : Finset Site, T ⊆ W → T.Nonempty → T ≠ W →
    ∃ p ∈ T, ∃ q ∈ W, q ∉ T ∧ neighbor p q

def across (W : Finset Site) := W.filter fun p => east p ∈ W
def upwards (W : Finset Site) := W.filter fun p => north p ∈ W
def filled (W : Finset Site) :=
  W.filter fun p => east p ∈ W ∧ north p ∈ W ∧ east (north p) ∈ W

def incident (p : Site) (right up : Bool) : Site :=
  (if right then p.1 else p.1-1, if up then p.2 else p.2-1)

def node (f g : ℤ → ℝ) (p : Site) : Point := (f p.1, g p.2)

def square (f g : ℤ → ℝ) (p : Site) : Box ℝ :=
  ⟨⟨f p.1, f (p.1+1)⟩, ⟨g p.2, g (p.2+1)⟩⟩

def mosaic (f g : ℤ → ℝ) (W : Finset Site) : Region :=
  ⋃ i ∈ W, boxSet (square f g i)

def component (P : Region) (x : Point) := closure (connectedComponentIn (interior P) x)

end Lax610153.CellGrid
