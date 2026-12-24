import Lax610153.TriangleGrid

/-!
---
title: Tree crossings and occurrences in the triangular grid
type: definition
---
The natural rank on cells certifies termination of predecessor walks.
Only the tree of tile labels will contribute to the size of a bag.
-/
noncomputable section
namespace Lax610153.GridCotree
open Lax610153.CellGrid Lax610153.TriangleGrid

structure CellTree (a b : ℤ) where
  root : Site
  prev : Site → Site
  ht : Site → ℕ
  mem : root ∈ board a b
  step : ∀ p ∈ board a b, p ≠ root →
    prev p ∈ board a b ∧ neighbor p (prev p) ∧ ht (prev p) < ht p

variable {a b : ℤ}

/-- Crossings removed from the dual graph. The seam attaches the
exterior to the tree at a single corner cell. -/
def removed (R : CellTree a b) : Finset Link :=
  insert seam (((board a b).erase R.root).image fun p => sideLink p (R.prev p))

def retained (R : CellTree a b) : Finset Link := links a b \ removed R

def sees (a b : ℤ) (S : Site → Prop) (t : Triangle) :=
  ∃ p ∈ vertices t, S (anchor a b p)

def bag {α : Type} (a b : ℤ) (tag : Site → α)
    (labels : α → Finset α) (t : Triangle) : Finset α :=
  open scoped Classical in
  (vertices t).biUnion fun p => labels (tag (anchor a b p))

end Lax610153.GridCotree
