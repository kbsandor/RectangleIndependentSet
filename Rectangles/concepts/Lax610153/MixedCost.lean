import Lax610153.CycleDivision
import Lax610153.Levels

/-!
---
title: Bounds for a mixed update
type: definition
---
The same budget covers the path domain and the number of cyclic strips
in each version. The walk cap bounds each strip length. Only the sums
of test intersections and of the path rows enter the two overlays.
-/
namespace Lax610153.MixedCost
open Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation Lax610153.Groups
open Lax610153.Predecessor Lax610153.Bands Lax610153.BandMaps Lax610153.ItineraryWindows
open Lax610153.Versions (Record base)
open Lax610153.CyclicStrip Lax610153.Availability Lax610153.ReturnBands Lax610153.Returns
open Lax610153.CycleRows Lax610153.PhaseCharts Lax610153.Traversals
open scoped Classical
variable {B : Cell} {A : Source B} {m s : ℕ}
open Lax610153.CycleCosts Lax610153.CycleOutput Lax610153.StripBounds
open Lax610153.StripFamily Lax610153.Required
variable {T : Source B}

noncomputable def divisions (_r : Record A m s) (z a : ℕ) :=
  6 * (z * (base s)^m + (12*a + 3*A.U.ncard)) + z

noncomputable def pathRows (r : Record A m s) (u : Record T m s) (z a : ℕ) :=
  let k := (base s)^m
  (k+1)^2 * chartSize u (a + chartSize r (z + divisions r z a * (2*k)) + a)

noncomputable def repack (u : Record T m s) (t b : ℕ) :=
  let k := (base s)^m
  let y := chartSize u (2*t+b) + chartSize u b
  cycleCost s k y ((k+2)*y) + 2*pathCost u k (2*t) b y ((k+2)*y)

noncomputable def nextSize (r : Record A m s) (u : Record T m s) (z a e : ℕ) :=
  let t := pathRows r u z a
  let b := 2 * (chartSize u (2*e) + (24*(m*t) + 6*T.U.ncard))
  repack u t b + divisions r z a

noncomputable def missingPairs (r : Record A m s) (M : Fin m → Layer s) (v : Fin m) :=
  {j ∈ A.D \ A.M | ¬represented A r.R (protectedPairs (M v)) j}.ncard

end Lax610153.MixedCost
