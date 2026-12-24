import Lax610153.Atlas

/-!
---
title: Extremal contact of a chain
type: definition
---
For parallel vertical spines use increasing height. For parallel
horizontal spines use increasing abscissa. This convention also
works with one frame side. For perpendicular spines add the distances
to the two axes. Only this last case uses the selected coordinates.
-/

namespace Lax610153.Orders
open Lax610153.Definitions Lax610153.Extensions Lax610153.Patterns
open Lax610153.Groups Lax610153.Sectors Lax610153.Mixed
open scoped Classical

def HasAxis (M : Set Rod) (A : Set (Option ℕ)) (v : Bool) := ∃ x, axisOf M A v x

noncomputable def center (M : Set Rod) (A : Set (Option ℕ)) (v : Bool) : ℝ :=
  if h : HasAxis M A v then Exists.choose h else 0

noncomputable def measureAt (M : Set Rod) (A : Set (Option ℕ)) (p : Point) : ℝ :=
  if HasAxis M A true ∧ HasAxis M A false
  then |p.1 - center M A true| + |p.2 - center M A false|
  else if HasAxis M A false then p.1 else p.2

noncomputable def direction (M : Set Rod) (A : Set (Option ℕ)) (p : Point) (v : Bool) : Bool :=
  if HasAxis M A v then decide (center M A v ≤ coord p v) else true

def labelsOf (L : Labels) : Set (Option ℕ) :=
  {n | ∃ d, n = horizontal L d ∨ n = vertical L d}

def ends (C : Set Cell) (L : Cell → Labels) : Set Incidence :=
  {z | z.1 ∈ C ∧ MixedAt (L z.1) z.2}

end Lax610153.Orders
