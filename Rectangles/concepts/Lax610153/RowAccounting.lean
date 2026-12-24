import Lax610153.MixedUpdate

/-!
---
title: Counting all geometric rows
type: definition
---
Each version has a path tiling on the complement of its cyclic
positions. Count path rows by strip and index, and cycle rows by
cycle and index. Include isolated rows and all versions.
-/
namespace Lax610153.RowAccounting
open Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation Lax610153.Groups
open Lax610153.Predecessor Lax610153.Bands Lax610153.BandMaps Lax610153.ItineraryWindows
open Lax610153.Versions (Record base)
open Lax610153.CyclicStrip Lax610153.Availability Lax610153.ReturnBands Lax610153.Returns
open Lax610153.CycleRows Lax610153.PhaseCharts Lax610153.Traversals
open scoped Classical
variable {B : Cell} {A : Source B} {m s : ℕ}
open Lax610153.StripFamily Lax610153.Strips

def slots (M : Layer s) := {p : Cycle s × ℕ | p.1 ∈ M.rings ∧ p.2 < p.1.len}

def rendered (r : Record A m s) (M : Fin m → Layer s) (V : Fin m → Set Strip) :=
  ∀ v, Tiling {x ∈ states r | ¬ onRing (M v).rings x} (M v).path (V v)

noncomputable def totalRows (M : Fin m → Layer s) (V : Fin m → Set Strip) :=
  ∑ v, ((locations (V v)).ncard + (slots (M v)).ncard)

noncomputable def size (r : Record A m s) (M : Fin m → Layer s) (V : Fin m → Set Strip) :=
  previousSize A + r.D.ncard + totalRows M V

def rowFactor (m k : ℕ) := 1 + m * ((k+1)^2 * (24 * (1 + 2*k + 2) + 12) + k)

def chartCoefficient (c : ℕ) := 24 * (c + 2) + 6

/-- The free third variable is the walk cap. All exponents here are constant. -/
def updateFactor (m s k : ℕ) :=
  let divisionCoefficient := 6 * (k + (12 + 3)) + 1
  let sourceCoefficient := chartCoefficient (1 + divisionCoefficient * (2 * k))
  let rowsCoefficient := (k + 1) ^ 2 * chartCoefficient (1 + sourceCoefficient + 1)
  let insertionCoefficient := 2 * (chartCoefficient 2 + (24 * (m * rowsCoefficient) + 6))
  let overlayCoefficient :=
    chartCoefficient (2 * rowsCoefficient + insertionCoefficient) + chartCoefficient insertionCoefficient
  let bankCoefficient := 2 * (overlayCoefficient + 2 * ((k + 2) * overlayCoefficient))
  let cycleCoefficient := (2 * s * (k + 1) + 1) * bankCoefficient * (s * (k + 1))
  let formalCoefficient := 2 * rowsCoefficient +
    2 * (chartCoefficient insertionCoefficient + 4 * (4 * s * (k + 1) + 2) * bankCoefficient)
  let residualCoefficient := 48 * (formalCoefficient + 2 * cycleCoefficient + 2) + 24
  let pathCoefficient :=
    (base s * (k + 1) + 1) ^ 2 * (24 * (residualCoefficient + 2 * cycleCoefficient + 2) + 12)
  cycleCoefficient + 2 * pathCoefficient + divisionCoefficient

def levelFactor (m s k : ℕ) := 57248 + updateFactor m s k * 85872

def fullFactor (m s k : ℕ) := rowFactor m k * (levelFactor m s k * 2)

end Lax610153.RowAccounting
