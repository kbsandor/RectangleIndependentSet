import Lax610153.ChainShapes
import Mathlib.Order.Hom.Basic

/-!
---
title: Sweeps in the coordinates of the two spines
type: definition
---
The Boolean identifies a vertical arm when true. In these coordinates
the ports are on the bottom and left. Before clamping, the horizontal
coordinate is time and the vertical coordinate is an increasing bijection
of time. A cut is the union of the right and upper edges of the moving
box, restricted to the open panel.
-/

namespace Lax610153.Sweeps
open Lax610153.Definitions Lax610153.Shapes Lax610153.Patterns
open Lax610153.Extensions Lax610153.Arms Lax610153.Panels Lax610153.Groups

def pair (v : Bool) (x y : ℝ) : Point := if v then (x,y) else (y,x)

def stick (v : Bool) (x h : ℝ) : Region := pair v x '' Set.Ioc 0 h

def clip (l r x : ℝ) := max l (min x r)

def window (l r : Point) (f : ℝ ≃o ℝ) (t : ℝ) : Point :=
  (clip l.1 r.1 t, clip l.2 r.2 (f t))

def face (q : Point) (v : Bool) : Region :=
  {z | coord z v = coord q v ∧ coord z (!v) ∈ Set.Icc 0 (coord q (!v))}

def cut (l r q : Point) : Region :=
  interior (band l r) ∩ (face q true ∪ face q false)

def event (f : ℝ ≃o ℝ) (v : Bool) (x : ℝ) : ℝ := if v then x else f.symm x

def passes (f : ℝ ≃o ℝ) (v : Bool) (x h : ℝ) : Prop :=
  if v then h < f x else f h < x

def sideOf (w : Stroke) := w.tip.rod.bar.vertical

def carried (M : Set Rod) (E : Set Stroke) (C : Set Cell) : Set Stroke :=
  {w ∈ E | w.tip.rod ∉ M ∧ ∃ x, AtBase M w.tip.rod x ∧ supported w.tip x (area C)}

end Lax610153.Sweeps
