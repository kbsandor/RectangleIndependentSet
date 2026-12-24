import Lax610153.CyclePhase

/-!
---
title: Trimmed rows and the path remainder
type: definition
---
Rows are indexed by an occurring phase and an ordinary step before
its return. Both copies at each position are reserved for the strip.
The residual relation removes all incident edges there.
-/
namespace Lax610153.CycleRows
open Lax610153.CyclePhase Lax610153.PhaseNames Lax610153.PhaseCharts
open Lax610153.Traversals Lax610153.Walks Lax610153.TimeRanges
open Lax610153.Bands Lax610153.ReturnBands Lax610153.ItineraryWindows
open scoped Classical
variable {α : Type} {s : ℕ}

def chosenRow (P E : Walks.System) (name : Edge → α) (J : α → α)
    (positive : α → Prop) (s : ℕ) (f : ℤ → α) (p l : ℕ)
    (h : ℝ ≃o ℝ) (num : ℝ → ℤ) :=
  selected (eligiblePhase (jump P E) name s positive) J f ∧
    Least s f p ∧ PeriodRow P E name s f p l h num

def rows (P E : Walks.System) (name : Edge → α) (J : α → α)
    (positive : α → Prop) (r : Fin s) :=
  {K : Set Tick | K.Nonempty ∧ ∃ f p l h num, chosenRow P E name J positive s f p l h num ∧
    ∃ i < l, K = (fun x => route P x i) '' trimmed (bases P E name s f) h num r}

def copies (F : Set (Set Tick)) := F ∪ (fun K => other '' K) '' F

def removeRows (V : Walks.System) (F : Set (Set Tick)) : Walks.System :=
  fun x y => V x y ∧ x ∉ ⋃₀ copies F ∧ y ∉ ⋃₀ copies F

def returnsOn (P : Walks.System) (I : Set Tick) (n : ℕ) : Walks.System :=
  fun x y => ∃ u ∈ I, ∃ i < n, route P u i = x ∧ other (route P u (i+1)) = y ∧
    (i+1 = n → route P u n ∈ I)

def stores (P E : Walks.System) (name : Edge → α) (J : α → α)
    (positive : α → Prop) (r : Fin s) : Walks.System :=
  fun x y => ∃ f p l h num, chosenRow P E name J positive s f p l h num ∧
    returnsOn P (trimmed (bases P E name s f) h num r) l x y

end Lax610153.CycleRows
