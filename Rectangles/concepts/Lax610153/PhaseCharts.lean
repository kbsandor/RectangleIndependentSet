import Lax610153.PhaseNames

/-!
---
title: Names for directed intervals and their reversals
type: definition
---
Use the two departure intervals of the two traversals as one
ordered symbol. The partition is refined through k+1 ordinary
steps on the pre-marker matching. The underlying chart tests
both the full domain and the domain of the new traversals.
-/
namespace Lax610153.PhaseCharts
open Lax610153.TimeRanges Lax610153.Traversals Lax610153.Readings Lax610153.Walks
open Lax610153.Orientation Lax610153.Paths Lax610153.ItineraryWindows
open Lax610153.ReturnTests Lax610153.Bands Lax610153.PhaseNames
open scoped Classical

variable {α : Type}

structure Guide (D : Set Tick) (P E : Walks.System) (k : ℕ)
    (Y Z : Set (Set Tick)) : Prop where
  chart : Charts D P Y
  fresh : ∀ x y, constantOn Y x y → (stop E x ↔ stop E y)
  split : Split D Z
  windows : ItineraryWindows.Windows P Y (k+1) Z

def Encodes (D : Set Tick) (Z : Set (Set Tick)) (color : Tick → α) :=
  ∀ x ∈ D, ∀ y ∈ D, color x = color y ↔ constantOn Z x y

def pairName (color : Tick → α) (x : Edge) := (color x.1,color x.2)

def betweenTicks (x z y : Tick) :=
  sameCopy x z ∧ sameCopy x y ∧
    ((time x ≤ time z ∧ time z ≤ time y) ∨ (time y ≤ time z ∧ time z ≤ time x))

def betweenEdges (x z y : Edge) :=
  betweenTicks x.1 z.1 y.1 ∧ betweenTicks x.2 z.2 y.2

def bases (P E : Walks.System) (name : Edge → α) (s : ℕ) (f : ℤ → α) :=
  {x | ∃ b, Occurs (jump P E) name s f b ∧ afterEdge (b 0) = x}

def goodBank (E : Walks.System) (name : Edge → α) (a : α) :=
  ¬ ∃ x y, E x y ∧ name (y,x) = a

def labels (D : Set Tick) (Z : Set (Set Tick)) (N : ℕ) :=
  {color : Tick → Fin (N+1) | Encodes D Z color}

end Lax610153.PhaseCharts
