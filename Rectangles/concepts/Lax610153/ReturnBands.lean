import Lax610153.LocalStrips

/-!
---
title: Row intervals along a return itinerary
type: definition
---
A return interval follows one spelling. Each point travels the same
number of steps and returns to its original outgoing copy. This gives
candidate rows before identifying disjoint cycles. The retained base
interval consists of whole blocks in the domain and its image.
-/
namespace Lax610153.ReturnBands
open Lax610153.Groups Lax610153.Bands Lax610153.Walks Lax610153.Orientation
open Lax610153.TimeRanges Lax610153.ItineraryWindows Lax610153.ReturnTests
open Lax610153.Trimming Lax610153.Returns Lax610153.Paths

structure Circuit (P : Walks.System) (I : Set Tick) (n : ℕ)
    (h : ℝ ≃o ℝ) (num : ℝ → ℤ) : Prop where
  band : Band I
  positive : 0 < n
  maps : ∀ i ≤ n, LocalMap I (fun x => route P x i)
  run : ∀ x ∈ I, follows P n (route P x)
  back : ∀ x ∈ I, sameCopy x (route P x n)
  numbering : Numbering h num
  read : ∀ x ∈ I, h (time x) = time (route P x n)
  common : ∀ x ∈ I, phase P n (spelling n (route P x)) = (h,num)

def trimmed {s : ℕ} (I : Set Tick) (h : ℝ ≃o ℝ) (num : ℝ → ℤ) (r : Fin s) :=
  I ∩ time ⁻¹' (whole h num r (time '' I))

end Lax610153.ReturnBands
