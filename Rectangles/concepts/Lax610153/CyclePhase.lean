import Lax610153.PhaseCharts

/-!
---
title: A periodic interval and its retained returns
type: definition
---
The base is exactly the set of arrivals after a chosen central
phase. The clock is used for all its occurrences and the available
formal return can cross a block boundary. A walk avoids the
retained bases in both directions when it is in the remainder.
-/
namespace Lax610153.CyclePhase
open Lax610153.PhaseNames Lax610153.PhaseCharts Lax610153.Walks Lax610153.Bands
open Lax610153.Traversals Lax610153.ReturnTests Lax610153.ReturnBands Lax610153.Trimming

variable {α : Type} {s : ℕ}

def entryEdge (P E : Walks.System) (name : Edge → α) (s : ℕ)
    (f : ℤ → α) (x : Edge) :=
  ∃ b, Occurs (jump P E) name s f b ∧ b 0 = x

structure PeriodRow (P E : Walks.System) (name : Edge → α) (s : ℕ)
    (f : ℤ → α) (p l : ℕ) (h : ℝ ≃o ℝ) (num : ℝ → ℤ) : Prop where
  circuit : Circuit P (bases P E name s f) l h num
  nearestAt : ∀ b, Occurs (jump P E) name s f b → nearest P E s name (b p) l (b 0)
  times : ∀ b, Occurs (jump P E) name s f b →
    h (time (afterEdge (b 0))) = time (afterEdge (b p))

def anchor (P E : Walks.System) (name : Edge → α) (J : α → α)
    (positive : α → Prop) (r : Fin s) (x : Edge) :=
  ∃ f p l h num, selected (eligiblePhase (jump P E) name s positive) J f ∧
    Least s f p ∧ PeriodRow P E name s f p l h num ∧ entryEdge P E name s f x ∧
    time (afterEdge x) ∈ whole h num r (time '' bases P E name s f)

def outside (P E : Walks.System) (name : Edge → α) (J : α → α)
    (positive : α → Prop) (r : Fin s) (b : ℕ → Edge) (L : ℕ) :=
  ∀ i < L, ¬anchor P E name J positive r (b i) ∧
    ¬anchor P E name J positive r (rev (b i))

end Lax610153.CyclePhase
