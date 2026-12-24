import Lax610153.CellGrid
import Mathlib.Data.Int.Interval

/-!
---
title: The triangular grid and its exterior band
type: definition
---
The centers of the original rectangular cells are indexed from
1 to a and 1 to b. Add one auxiliary row or column along each
outside edge. A triangle is indexed by the lower left corner
of its square and the choice of the southeast or northwest half.
The exterior cells will all carry the label of cell (1,1).
-/
noncomputable section
namespace Lax610153.TriangleGrid
open Lax610153.CellGrid

abbrev Triangle := Site × Bool
abbrev Link := Site × Fin 3

def board (a b : ℤ) : Finset Site := Finset.Icc 1 a ×ˢ Finset.Icc 1 b

def faces (a b : ℤ) : Finset Triangle :=
  (Finset.Icc 0 a ×ˢ Finset.Icc 0 b) ×ˢ Finset.univ

def vertices (t : Triangle) : Finset Site :=
  {t.1, east (north t.1), if t.2 then north t.1 else east t.1}

/-- Links cross a diagonal, a vertical side or a horizontal side.
Only sides with two incident triangles are included. -/
def links (a b : ℤ) : Finset Link :=
  ((Finset.Icc 0 a ×ˢ Finset.Icc 0 b) ×ˢ {0}) ∪
  ((Finset.Icc 1 a ×ˢ Finset.Icc 0 b) ×ˢ {1}) ∪
  ((Finset.Icc 0 a ×ˢ Finset.Icc 1 b) ×ˢ {2})

def firstFace (e : Link) : Triangle := (e.1, decide (e.2 = 1))

def secondFace (e : Link) : Triangle :=
  if e.2 = 0 then (e.1,true)
  else if e.2 = 1 then ((e.1.1 - 1,e.1.2),false)
  else ((e.1.1,e.1.2 - 1),true)

def otherEnd (e : Link) : Site :=
  if e.2 = 0 then east (north e.1)
  else if e.2 = 1 then north e.1 else east e.1

def sideLink (p q : Site) : Link :=
  ((min p.1 q.1,min p.2 q.2), if p.1 = q.1 then 1 else 2)

/-- The link from the bottom left square to the next square on its right.
Removing this link opens the exterior cycle. -/
def seam : Link := ((1,0),1)

def outside (a b : ℤ) (t : Triangle) : Prop :=
  t.1.1 = 0 ∨ t.1.1 = a ∨ t.1.2 = 0 ∨ t.1.2 = b

def anchor (a b : ℤ) (p : Site) : Site :=
  if p ∈ board a b then p else (1,1)

end Lax610153.TriangleGrid
