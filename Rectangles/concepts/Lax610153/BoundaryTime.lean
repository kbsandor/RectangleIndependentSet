import Lax610153.GridIndex

/-!
---
title: Boundary times and the four boundary colors
type: definition
---
Each point of the simple frontier gets its unique parameter in the
half-open traversal. Four selected corner times cut the traversal
into intervals. The last interval wraps through parameter zero.
-/
noncomputable section
namespace Lax610153.BoundaryTime
open Lax610153.CellGrid Lax610153.GridIndex Lax610153.Definitions

structure Gates where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  ab : a < b
  bc : b < c
  cd : c < d

def band (g : Gates) (x : ℝ) : Color :=
  if x < g.a then 3 else if x < g.b then 0 else if x < g.c then 1 else if x < g.d then 2 else 3

def times (W : Finset Site) (τ : Site → ℝ) (t : ℝ) :=
  ∃ x, (∃ y, edge W x y) ∧ τ x = t

def gap (U : ℝ → Prop) (x y : ℝ) :=
  (∀ u, U u → ¬ (x < u ∧ u < y)) ∨ (∀ v, U v → ¬ (v < x ∨ y < v))

def betweenCount (D : Finset ℝ) (x y : ℝ) :=
  (D.filter fun t => min x y < t ∧ t < max x y).card

def outsideCount (D : Finset ℝ) (x y : ℝ) :=
  (D.filter fun t => t < min x y ∨ max x y < t).card

end Lax610153.BoundaryTime
