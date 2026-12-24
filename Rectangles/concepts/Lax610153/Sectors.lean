import Lax610153.Mixed
import Lax610153.Rotate

/-!
---
title: Quadrants at wall junctions
type: definition
---
A sign pair points into the rectangle from a corner. True means
increasing. A sector needs a nontrivial wall interval along each
of its two edges. At a stop the incoming rod occupies the direction
back towards its origin. The other sign distinguishes the two sectors.
-/

namespace Lax610153.Sectors
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines Lax610153.Mixed

abbrev Dir := Bool × Bool

def edge (I : Interval ℝ) (a : Bool) := if a then I.lo else I.hi

def corner (R : Box ℝ) (d : Dir) : Point := (edge R.x d.1, edge R.y d.2)

def horizontal (L : Labels) (d : Dir) := if d.2 then L.south else L.north

def vertical (L : Labels) (d : Dir) := if d.1 then L.west else L.east

def MixedAt (L : Labels) (d : Dir) := horizontal L d ≠ vertical L d

noncomputable def shift (p : Point) (v a : Bool) (s : ℝ) : Point :=
  if v then (p.1, offset p.2 s a) else (offset p.1 s a, p.2)

def Branch (W : Region) (p : Point) (v a : Bool) : Prop :=
  ∃ t : ℝ, 0 < t ∧ ∀ s ∈ Set.Icc 0 t, shift p v a s ∈ W

def Sector (W : Region) (p : Point) (d : Dir) : Prop :=
  Branch W p false d.1 ∧ Branch W p true d.2

def Carrier (B : Box ℝ) (D : Set Rod) (E : Set Stroke) (p : Point)
    (v : Bool) : Option ℕ → Prop
  | none => if v then p.1 = B.x.lo ∨ p.1 = B.x.hi else p.2 = B.y.lo ∨ p.2 = B.y.hi
  | some n => ∃ i ∈ D, i.bar.vertical = v ∧ i.label = n ∧ p ∈ extended i E

noncomputable def stopAt (w : Stroke) := ray w.tip w.len

def atStop (w : Stroke) (a : Bool) : Dir :=
  if w.tip.rod.bar.vertical then (a, !w.tip.high) else (!w.tip.high, a)

def Base (M : Set Rod) (i : Rod) (p : Point) : Prop :=
  p ∈ points i.bar ∧ ∃ k ∈ M, i.label = k.label ∧ p ∈ points k.bar

def atCrossing (M : Set Rod) (p : Point) (D : Set Rod) : Prop :=
  ∃ i ∈ D \ M, Base M i p

end Lax610153.Sectors
