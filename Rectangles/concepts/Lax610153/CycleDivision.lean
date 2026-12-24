import Lax610153.StripFamily

/-!
---
title: Splitting the old cyclic strips
type: definition
---
Each parameter interval is a union of whole blocks. A slice carried
intact with regular clocks is set aside. The remaining slices join
the old path relation before it is transported.
-/
namespace Lax610153.CycleDivision
open Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation Lax610153.Groups
open Lax610153.Predecessor Lax610153.Bands Lax610153.BandMaps Lax610153.ItineraryWindows
open Lax610153.Versions (Record base)
open Lax610153.CyclicStrip Lax610153.Availability Lax610153.ReturnBands Lax610153.Returns
open Lax610153.CycleRows Lax610153.PhaseCharts Lax610153.Traversals
open scoped Classical
variable {B : Cell} {A : Source B} {m s : ℕ}
open Lax610153.StripFamily Lax610153.Paths
abbrev Slice (s : ℕ) := Cycle s × Set ℝ
variable {F : Walks.System}

def saved (F : Walks.System) (p : Slice s) :=
  Regular (transport p.1 p.2 F) ∧ carries p.1 p.2 F

def piece (p : Slice s) := edges p.1 (part p.1 p.2)

structure Division (R : Set (Cycle s)) (F : Walks.System) (D : Set (Slice s)) : Prop where
  finite : D.Finite
  parent : ∀ p ∈ D, p.1 ∈ R
  whole : ∀ p ∈ D, wholePart p.1 p.2
  apart : ∀ p ∈ D, ∀ q ∈ D, p.1 = q.1 → ∀ z ∈ p.2, z ∈ q.2 → p = q
  cover : ∀ C ∈ R, ∀ z ∈ time '' C.base, ∃ W, (C,W) ∈ D ∧ z ∈ W
  opened : ∀ p ∈ D, ¬saved F p → short (moved F (piece p)) (s*p.1.len)

def openedSet (F : Walks.System) (D : Set (Slice s)) := {p ∈ D | ¬saved F p}

def active (M : Layer s) (F : Walks.System) (D : Set (Slice s)) : Walks.System :=
  fun x y => M.path x y ∨ ∃ p ∈ openedSet F D, piece p x y

noncomputable def frozen (F : Walks.System) (D : Set (Slice s)) :=
  (fun p : Slice s => transport p.1 p.2 F) '' {p ∈ D | saved F p}

end Lax610153.CycleDivision
