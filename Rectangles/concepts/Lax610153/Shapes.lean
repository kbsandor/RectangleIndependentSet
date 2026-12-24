import Lax610153.PanelLemma

/-!
---
title: Cross sections and differences of anchored boxes
type: definition
---
A signed coordinate measures distance on a specified side of a line.
The strip added between two comparable contacts is the regularized
difference of the anchored boxes. A coordinate contributes a closed
strip only when its width is positive.
-/

namespace Lax610153.Shapes
open Lax610153.Definitions Lax610153.Groups Lax610153.Sectors Lax610153.Patterns
open Lax610153.Mixed Lax610153.Regions

def rel (o : ℝ) (a : Bool) (x : ℝ) : ℝ := if a then x - o else o - x

def chart (o : Point) (a : Dir) (p : Point) : Point :=
  (rel o.1 a.1 p.1, rel o.2 a.2 p.2)

def band (l r : Point) : Region :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 ≤ r.1 ∧ p.2 ≤ r.2 ∧
    ((l.1 < r.1 ∧ l.1 ≤ p.1) ∨ (l.2 < r.2 ∧ l.2 ≤ p.2))}

def anchored (r : Point) : Region := Set.Icc 0 r.1 ×ˢ Set.Icc 0 r.2

def slab (v : Bool) (l r b t : ℝ) : Region :=
  {p | coord p v ∈ Set.Icc l r ∧ coord p (!v) ∈ Set.Icc b t}

def contactsOf (C : Set Cell) (L : Cell → Labels) : Set Point :=
  {p | ∃ R ∈ C, ∃ d, MixedAt (L R) d ∧ p = corner R d}

def insideDir (a d : Dir) : Prop :=
  (d.1 = a.1 ∧ d.2 ≠ a.2) ∨ (d.1 ≠ a.1 ∧ d.2 = a.2)

def strip (o : Point) (a : Dir) (R : Cell) (p q : Point) : Prop :=
  (0 ≤ p.1 ∧ 0 ≤ p.2) ∧ p < q ∧
  (p.1 = q.1 ∨ p.2 = q.2) ∧ 0 < q.1 ∧ 0 < q.2 ∧
  ∀ z, z ∈ boxSet R ↔ chart o a z ∈ band p q

end Lax610153.Shapes
