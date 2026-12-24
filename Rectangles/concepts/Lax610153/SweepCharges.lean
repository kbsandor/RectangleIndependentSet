import Lax610153.WholeStrips

/-!
---
title: Charges at a stopped scale
type: definition
---
A segment strictly respects a cut if it lies in the interior or
misses the entire closed cut region. A row's swept region includes
the limits at both endpoints of its time interval.
-/
namespace Lax610153.SweepCharges
open Lax610153.Definitions Lax610153.Groups Lax610153.Extensions Lax610153.Predecessor
open Lax610153.Spines Lax610153.Combs Lax610153.Panels Lax610153.Provisional
open Lax610153.TimeRanges Lax610153.BandRegions Lax610153.WholeStrips
open Lax610153.StripSchedule Lax610153.StripFamily Lax610153.Required
open Lax610153.Versions (Record)

variable {B : Cell} {ι : Type} {m s : ℕ} {A : Source B}

def respects (e : Segment) (P : Region) :=
  points e ⊆ interior P ∨ Disjoint (points e) P

def limits (S : ι → Segment) (V : Finset ι) (A : Source B) (d : ℕ) :=
  (∀ C ∈ A.U, ∀ t : Segment, points t ⊆ frontier (area C) →
    (contacts S V t).card ≤ 18*(d+2)) ∧
  (∀ C ∈ A.U, ∀ t, CutBound S V d ((A.m C).cutAt t))

def span (A : Source B) (I : Set Tick) :=
  ((A.m (panel I)).part (lower I) (upper I)).region

def protectedAt (r : Record A m s) (X : Sheet m s) (v : Fin m) (j : Rod) :=
  represented A r.R (protectedPairs (X.layers v)) j

def cutCount (W : Finset (Index s)) (cuts : Index s → Finset ℝ) :=
  ∑ i ∈ W, (cuts i).card

def followsCuts (A : Source B) (cuts : Index s → Finset ℝ) (i : Index s) (e : Segment) :=
  points e ⊆ interior (zone A i) ∧ ∀ t ∈ cuts i, respects e (portion A i t)

end Lax610153.SweepCharges
