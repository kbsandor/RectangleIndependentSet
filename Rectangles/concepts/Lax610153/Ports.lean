import Lax610153.Fragments

/-!
---
title: Port intervals on spine lines
type: definition
---
For a group and a marked rod take the union of its tile sides
on the support of that rod. Coordinates on this line are the
coordinates along the rod. Only nonempty intervals are ports.
-/

namespace Lax610153.Ports
open Lax610153.Extensions Lax610153.Groups Lax610153.Arms Lax610153.Mixed
open Lax610153.Sectors Lax610153.Orders Lax610153.Patterns

def spanOf (R : Cell) (v : Bool) : Set ℝ :=
  Set.Icc (normalAxis R (!v)).lo (normalAxis R (!v)).hi

def port (C : Set Cell) (i : Rod) : Set ℝ :=
  {t | ∃ R ∈ C, Faces R i ∧ t ∈ spanOf R i.bar.vertical}

def ports (C : Set Cell) (M : Set Rod) : Set Rod :=
  {i ∈ M | (port C i).Nonempty}

def atPort (C : Set Cell) (M : Set Rod) (w : Stroke) (x : ℝ) : Prop :=
  ∃ i ∈ ports C M, i.label = w.tip.rod.label ∧
    w.tip.rod.bar.level ∈ interior (port C i) ∧
    along w.tip.rod.bar x = along i.bar w.tip.rod.bar.level

def jump (R : Cell) (l : Labels) (v : Bool) : Set ℝ :=
  {t | ∃ d e, MixedAt l d ∧ MixedAt l e ∧
     t ∈ Set.Icc (coord (corner R d) (!v)) (coord (corner R e) (!v))}

end Lax610153.Ports
