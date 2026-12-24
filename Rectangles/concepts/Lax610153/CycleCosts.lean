import Lax610153.CycleRows

/-!
---
title: Interval counts for a periodic update
type: definition
---
These are explicit upper bounds from the chart refinements. For
fixed version and length parameters they are linear in the numbers
of old intervals, new intervals, chart cells and panels.
-/
namespace Lax610153.CycleCosts
open Lax610153.Groups Lax610153.Predecessor Lax610153.Bands
open Lax610153.StripBounds Lax610153.Versions Lax610153.Strips
open Lax610153.CycleRows Lax610153.PhaseCharts Lax610153.Traversals
open Lax610153.WindowTests Lax610153.ReturnTests Lax610153.Deletions
open Lax610153.Availability Lax610153.LocalStrips
open scoped Classical
variable {B : Cell} {T : Source B} {m s : ℕ} {α : Type}

def cycleCost (s k y z : ℕ) :=
  (2*s*(k+1)+1) * (2*(y+2*z)) * (s*(k+1))

noncomputable def formalCost (out : Record T m s) (k a b y z : ℕ) :=
  a + 2 * (chartSize out b + 4 * (4*s*(k+1)+2) * (2*(y+2*z)))

noncomputable def residualCost (out : Record T m s) (k a b y z : ℕ) :=
  48 * (formalCost out k a b y z + 2*cycleCost s k y z + 2*out.D.ncard) + 24*T.U.ncard

def reserved (F E : Walks.System) (U : Systems m) (w : TimeRanges.Tick → Fin m)
    (names : Fin m → Edge → α × α) (v : Fin m) (r : Fin s) :=
  rows (prior F E U w v) (newly E w v) (names v) Prod.swap
    (goodBank (kept E w v) (names v)) r

def cycles (F E : Walks.System) (U : Systems m) (w : TimeRanges.Tick → Fin m)
    (names : Fin m → Edge → α × α) (v : Fin m) (r : Fin s) :=
  stores (prior F E U w v) (newly E w v) (names v) Prod.swap
    (goodBank (kept E w v) (names v)) r

noncomputable def residual [Fintype α] (F E : Walks.System) (U : Systems m)
    (w : TimeRanges.Tick → Fin m) (names : Fin m → Edge → α × α)
    (ch : Deletions.Choice m s (Alphabet s (α × α))) (v : Fin m) :=
  removeRows (formal F E U w (actualTests s F E U w names) ch v)
    (reserved F E U w names v (ch.shift v))

end Lax610153.CycleCosts
