import Lax610153.Groups

/-!
---
title: Spines and directions within a group
type: definition
---
The normal coordinate of a vertical side is x. That of a horizontal
side is y. The sign on the normal points into the tile. For checking
local configurations it suffices to know which label has a spine on
a given support, and which two labels occur at a corner.
-/

namespace Lax610153.Patterns
open Lax610153.Definitions Lax610153.Ranking Lax610153.Extensions Lax610153.Sectors
open Lax610153.Groups Lax610153.Mixed

def coord (p : Point) (v : Bool) := if v then p.1 else p.2

def sign (d : Dir) (v : Bool) := if v then d.1 else d.2

def nameAt (L : Labels) (d : Dir) (v : Bool) :=
  if v then vertical L d else horizontal L d

def pairAt (L : Labels) (d : Dir) : Set (Option ℕ) := {horizontal L d, vertical L d}

def spineAt (M : Set Rod) (a : Option ℕ) (v : Bool) (x : ℝ) : Prop :=
  ∃ i ∈ M, some i.label = a ∧ i.bar.vertical = v ∧ i.bar.level = x

def axisOf (M : Set Rod) (A : Set (Option ℕ)) (v : Bool) (x : ℝ) : Prop :=
  ∃ a ∈ A, spineAt M a v x

def onSpine (M : Set Rod) (R : Cell) (L : Labels) (d : Dir) (v : Bool) : Prop :=
  spineAt M (nameAt L d v) v (coord (corner R d) v)

def LocalRule (M : Set Rod) (R : Cell) (L : Labels) : Prop :=
  ∀ d : Dir, (¬ MixedAt L d → onSpine M R L d false ∨ onSpine M R L d true) ∧
    (MixedAt L d → ¬ (onSpine M R L d false ∧ onSpine M R L d true))

def away (x c : ℝ) (b : Bool) : Prop := if b then c ≤ x else x ≤ c

def farther (x y : ℝ) (b : Bool) : Prop := if b then x < y else y < x

end Lax610153.Patterns
