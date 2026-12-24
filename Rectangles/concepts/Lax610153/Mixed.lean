import Lax610153.Lines

/-!
---
title: Side labels and mixed corners
type: definition
---
The frame has label none. Each other straight side belongs to one
extended rod and inherits the number of that rod's comb. The count
runs once around the rectangle from the bottom side.
-/

namespace Lax610153.Mixed
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Extensions Lax610153.Lines

def carries (B : Box ℝ) (D : Set Rod) (E : Set Stroke) (s : Segment) : Option ℕ → Prop
  | none => points s ⊆ rim B
  | some n => (∃ p ∈ points s, p ∈ openBox B) ∧
      ∃ i ∈ D, i.label = n ∧ onLine s i.bar ∧ points s ⊆ extended i E

structure Labels where
  south : Option ℕ
  east : Option ℕ
  north : Option ℕ
  west : Option ℕ

def labelled (B : Box ℝ) (D : Set Rod) (E : Set Stroke)
    (R : Box ℝ) (h : proper R) (a : Labels) : Prop :=
  carries B D E ⟨false,R.x.lo,R.x.hi,R.y.lo,h.1⟩ a.south ∧
  carries B D E ⟨true,R.y.lo,R.y.hi,R.x.hi,h.2⟩ a.east ∧
  carries B D E ⟨false,R.x.lo,R.x.hi,R.y.hi,h.1⟩ a.north ∧
  carries B D E ⟨true,R.y.lo,R.y.hi,R.x.lo,h.2⟩ a.west

def changeAt (a b : Option ℕ) : ℕ := if a = b then 0 else 1

def mixed (a : Labels) : ℕ :=
  changeAt a.south a.east + changeAt a.east a.north +
    changeAt a.north a.west + changeAt a.west a.south

end Lax610153.Mixed
