import Lax610153.StripPrefixes

/-!
---
title: From panel times to swept regions
type: definition
---
Read all subintervals whose open interior is in the specified set
of panel times. The closed motion slice fills the two ends.
Including or excluding a single endpoint creates no extra area.
-/
namespace Lax610153.BandRegions
open Lax610153.Groups Lax610153.Predecessor Lax610153.TimeRanges Lax610153.Bands
open Lax610153.Definitions Lax610153.Regions
open scoped Classical
variable {B : Cell}

noncomputable def panel (I : Set Tick) : Set Cell :=
  if h : I.Nonempty then h.choose.1.1 else ∅

noncomputable def lower (I : Set Tick) := sInf (time '' I)

noncomputable def upper (I : Set Tick) := sSup (time '' I)

def sweep (A : Source B) (f : Tick → Prop) : Region :=
  {p | ∃ C ∈ A.U, ∃ a b : ℝ, a ≤ b ∧
    (∀ t ∈ Set.Ioo a b, ∃ d, f ((C,t),d)) ∧ p ∈ ((A.m C).part a b).region}

end Lax610153.BandRegions
