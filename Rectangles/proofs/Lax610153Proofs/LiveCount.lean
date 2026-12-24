import Lax610153Proofs.PairingIntervals

namespace Lax610153Proofs
open Lax610153.Predecessor
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines
open Lax610153.Shapes Lax610153.ChainShapes
open Lax610153.Tiling Lax610153.Mixed Lax610153.Rotate Lax610153.Sectors Lax610153.Groups Lax610153.Patterns Lax610153.Atlas Lax610153.Orders Lax610153.Panels Lax610153.Banks Lax610153.Arms Lax610153.Fragments Lax610153.Ports Lax610153.PanelLemma Lax610153.Combs
open Lax610153.Sweeps Lax610153.Schedules Lax610153.Transfer
open Lax610153.Pieces
open Lax610153.Copies Lax610153.Provisional
open Lax610153.Transport
open Lax610153.Slices
open Lax610153.TimeRanges Lax610153.Update
open Lax610153.Subdivision Lax610153.Children Lax610153.Refinement

variable {B R : Cell} {A : Source B} {N : Layout B} {C K : Set Cell} {w u : Stroke} {x t : ℝ} {i j : Rod}
variable {s : Slot} {I : Set Slot} {Q : Set Cell} {m : Motion}
variable {p r : Child} {G : Lax610153.Children.Family A N}
variable {z y : Entry × Entry} {H : Entry → Set ℝ}
variable {ι : Type} {S : ι → Segment} {q r' : State ι} {g : Rules ι} {d : ℕ}
variable {J L : Entry × Entry → Set ℝ} {T : Source B}

open Lax610153.Walks
variable {R' V : Ranges} {P : Lax610153.Walks.System}

open Lax610153.Required
open Lax610153.Intervals
variable {D D' : Set Arc} {e e' : Arc} {a b c : Tick}

/-- Only nonempty fresh intervals need to be charged. Each link
has a nonempty transfer interval by the geometric step. -/
theorem live_interval_count (keep : A.D ⊆ T.D) (marks : A.M ⊆ T.M)
    (step : GeometricStep S q d G T H J L) (table : Presentation A R' P D) :
    (inherited G J D ∪ added G H L).ncard ≤
      D.ncard + 2 * (links G).ncard + (Live (meetings G H) L).ncard := by
  rw [step.next.drawing] at keep
  rw [step.next.marks] at marks
  have sep := link_separation keep marks step.hulls step.transfer
  have bound := (inherited_bound table step.transfer sep).2
  have finite : (Live (meetings G H) L).Finite :=
    step.pairing.finite.subset (fun _ hz => hz.1)
  exact (Set.ncard_union_le _ _).trans (Nat.add_le_add bound (Set.ncard_image_le finite))

end Lax610153Proofs
