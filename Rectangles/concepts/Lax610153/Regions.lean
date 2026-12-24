import Lax610153.Definitions
import Mathlib.Data.Set.Card
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.DenselyOrdered

/-!
---
title: Regions and boundary complexity
type: definition
---
A region is a finite union of closed boxes of positive area. A disk has
one simple closed boundary. A corner contributes one turn when one or
three local quadrants are occupied. Two opposite occupied quadrants
contribute two turns. Thus straight portions do not acquire extra sides
from subdivisions of the grid.
-/

namespace Lax610153.Regions
open Lax610153.Ranking Lax610153.Definitions

def boxSet (A : Box ℝ) : Region :=
  Set.Icc A.x.lo A.x.hi ×ˢ Set.Icc A.y.lo A.y.hi

def IsRegion (P : Region) : Prop :=
  ∃ (k : ℕ) (A : Fin k → Box ℝ), (∀ i, proper (A i)) ∧ P = ⋃ i, boxSet (A i)

def IsDisk (P : Region) : Prop :=
  IsRegion P ∧ ∃ γ : ℝ → Point, ContinuousOn γ (Set.Icc 0 1) ∧ γ 0 = γ 1 ∧
    Set.InjOn γ (Set.Ico 0 1) ∧ γ '' Set.Icc 0 1 = frontier P

def offset (p t : ℝ) (positive : Bool) : ℝ := if positive then p + t else p - t

def quadrant (P : Region) (p : Point) (right up : Bool) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Set.Ioo 0 δ, ∀ y ∈ Set.Ioo 0 δ,
    (offset p.1 x right, offset p.2 y up) ∈ P

/-- The extra Boolean distinguishes the two incidences of a point contact. -/
def corners (P : Region) : Set (Point × Bool) :=
  {z | let q := quadrant P z.1
       let a := q true true ↔ q false false
       let b := q false true ↔ q true false
       (z.2 = false ∧ ¬ (a ↔ b)) ∨ (a ∧ b ∧ ¬ (q true true ↔ q false true))}

noncomputable def sides (P : Region) : ℕ := (corners P).ncard

def IsFrame {n : ℕ} (B : Fin n → Box ℕ) (F : Region) : Prop :=
  (∃ A : Box ℝ, proper A ∧ F = boxSet A) ∧ ∀ i, closed (B i) ⊆ interior F

/-- Rank zero has one unit of clearance from the left and bottom. -/
def frame (n : ℕ) : Region :=
  Set.Icc (-1 : ℝ) (2 * n) ×ˢ Set.Icc (-1 : ℝ) (2 * n)

end Lax610153.Regions
