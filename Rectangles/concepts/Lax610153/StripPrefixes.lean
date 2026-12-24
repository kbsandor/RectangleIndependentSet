import Lax610153.PrefixOrder
import Lax610153.StripSchedule

/-!
---
title: Prefixes in the time coordinates of a version
type: definition
---
A prefix is taken within one strip. The predicates forget the
outgoing copy and keep the panel and time. A common event means
that the two copies enter the same strip together for every threshold.
-/
namespace Lax610153.StripPrefixes
open Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation Lax610153.Groups
open Lax610153.Predecessor Lax610153.Bands Lax610153.BandMaps Lax610153.ItineraryWindows
open Lax610153.Versions (Record base)
open Lax610153.CyclicStrip Lax610153.Availability Lax610153.ReturnBands Lax610153.Returns
open Lax610153.CycleRows Lax610153.PhaseCharts Lax610153.Traversals
open scoped Classical
variable {B : Cell} {A : Source B} {m s : ℕ}
open Lax610153.StripFamily Lax610153.Strips Lax610153.PrefixOrder Lax610153.StripSchedule

def pathReading (u : Strip) (z : ℝ) (a : Tick) :=
  ∃ x ∈ u.start, time x ≤ z ∧ ∃ i ≤ u.len, (u.route x i).1 = a.1

def togetherAt (f : ℝ → Tick → Prop) (a b : Tick) :=
  (∃ z, f z a) ∧ ∀ z, f z a ↔ f z b

def oneEvent (X : Sheet m s) (v : Fin m) (a b : Tick) :=
  (∃ u ∈ X.paths v, togetherAt (pathReading u) a b) ∨
  ∃ C ∈ (X.layers v).rings, togetherAt (reading C) a b

def intervals (f : Tick → Prop) (k : ℕ) :=
  ∃ W : Set (Set Tick), W.Finite ∧ W.ncard ≤ k ∧ (∀ I ∈ W, Band I) ∧
    ∀ a, f a ↔ ∃ I ∈ W, ∃ x ∈ I, x.1 = a.1

end Lax610153.StripPrefixes
