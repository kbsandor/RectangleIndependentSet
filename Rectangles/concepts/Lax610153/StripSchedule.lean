import Lax610153.RowAccounting

/-!
---
title: A sequence of updates with the same version indices
type: definition
---
The pairing schedule supplies the common geometric records. Each
transition carries a separate family of strips, including the actual
omission choice and the bound on the number of rows. An empty stopped
frame may be skipped.
-/
namespace Lax610153.StripSchedule
open Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation Lax610153.Groups
open Lax610153.Predecessor Lax610153.Bands Lax610153.BandMaps Lax610153.ItineraryWindows
open Lax610153.Versions (Record base)
open Lax610153.CyclicStrip Lax610153.Availability Lax610153.ReturnBands Lax610153.Returns
open Lax610153.CycleRows Lax610153.PhaseCharts Lax610153.Traversals
open scoped Classical
variable {B : Cell} {A : Source B} {m s : ℕ}
open Lax610153.StripFamily Lax610153.Strips Lax610153.RowAccounting Lax610153.MixedCost
open Lax610153.MixedUpdate Lax610153.Spines Lax610153.Combs Lax610153.Transfer
open Lax610153.Subdivision Lax610153.Refinement Lax610153.Update Lax610153.Levels
open Lax610153.Versions
variable {ι α : Type} {S : ι → Segment} {T : Source B}

structure Sheet (m s : ℕ) where
  layers : Fin m → Layer s
  paths : Fin m → Set Strip

def presents (r : Record A m s) (X : Sheet m s) :=
  valid r X.layers (2*totalRows X.layers X.paths) ∧ rendered r X.layers X.paths

noncomputable def Q (r : Record A m s) (X : Sheet m s) :=
  RowAccounting.size r X.layers X.paths

variable [DecidableEq ι] [LinearOrder α]

def followsLevel (h k : Level S B m s) (d : ℕ) (X Y : Sheet m s) :=
  (h = k ∧ Initial h.A h.book ∧ X = Y) ∨
  ∃ (N : Layout B) (G : Children.Family h.A N) (H : Entry → Set ℝ) (J K : Entry × Entry → Set ℝ),
    GeometricStep S k.q d G k.A H J K ∧
    Progress h.q k.q G H J K h.book k.book ∧
    Updated h.q k.q h.book k.book (change G J h.book.R k.book.R) (fresh G H K k.book.R)
      X.layers Y.layers (nextSize h.book k.book (2*totalRows X.layers X.paths)
        (links G).ncard (meetings G H).ncard) ∧
    Q k.book Y ≤ fullFactor m s ((base s)^m) * (Q h.book X + k.A.M.ncard)

inductive Trail (g : Rules ι) (policy : Policy S B m s α) :
    Level S B m s → Sheet m s → List ℕ → Level S B m s → Sheet m s → ℕ → Prop
  | nil {h X} : presents h.book X → Trail g policy h X [] h X 0
  | cons {h k t X Y Z d ds total} : presents h.book X → Advance g policy h d k →
      followsLevel h k d X Y → Trail g policy k Y ds t Z total →
      Trail g policy h X (d :: ds) t Z (k.A.M.ncard + total)

end Lax610153.StripSchedule
