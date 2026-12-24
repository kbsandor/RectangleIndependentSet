import Lax610153Proofs.IntervalGraph
import Lax610153Proofs.PortSigns
import Lax610153Proofs.ReturnOrder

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
open Lax610153.Orientation

/-- Opposite signs at the ports and the change of copy at each
arrival cancel on every fixed returning itinerary. -/
theorem increasing_returns (next : Next G T) (table : Presentation T V P D)
    (range : Within T.U T.P (carried T.M T.E) T.m (fun z => port z.1 z.2) V) :
    increasingReturns P := by
  obtain ⟨f,swap,signs⟩ := indexed_signs next range
  exact return_order f swap (pairing_sign table range signs)

private theorem directed_union {a b : Tick} :
    directed T V (D ∪ D') a b ↔ directed T V D a b ∨ directed T V D' a b := by
  simp only [directed, Set.mem_union, or_and_right, exists_or]

/-- The number of *additional* common intervals is bounded by twice
the number of transfers plus the number of fresh meetings. -/
theorem interval_update (keep : A.D ⊆ T.D) (marks : A.M ⊆ T.M)
    (step : GeometricStep S q d G T H J L) (bnd : Bounded G H J L R' V)
    (table : Presentation A R' P D) :
    let new := joined (change G J R' V) P (fresh G H L V)
    let pieces := inherited G J D ∪ added G H L
    Presentation T V new pieces ∧
      pieces.ncard ≤ D.ncard + 2 * (links G).ncard + (meetings G H).ncard ∧
      increasingReturns new := by
  rw [step.next.drawing] at keep
  rw [step.next.marks] at marks
  have sep := link_separation keep marks step.hulls step.transfer
  obtain ⟨fin,n⟩ := inherited_bound table step.transfer sep
  have apart := inherited_apart table sep
  have ok := inherited_valid keep marks step table
  obtain ⟨fin',n',ok',apart',graph⟩ := fresh_arcs step V
  have out : Presentation T V (joined (change G J R' V) P (fresh G H L V))
      (inherited G J D ∪ added G H L) := by
    refine ⟨fin.union fin',?_,?_,?_⟩
    · rintro e (he|he)
      · exact (ok _ he).1
      · exact (ok' _ he).1
    · rintro e (he|he) f (hf|hf) eq ne
      · exact apart _ he _ hf eq ne
      · exact ((ok' _ hf).2 (eq ▸ (ok _ he).2)).elim
      · exact ((ok' _ he).2 (eq.symm ▸ (ok _ hf).2)).elim
      · exact apart' _ he _ hf eq ne
    · intro a b
      rw [joined,inherited_graph step.next bnd table,graph,graph,directed_union,directed_union]
      tauto
  exact ⟨out,(Set.ncard_union_le _ _).trans (Nat.add_le_add n n'),
    increasing_returns step.next out (retain_ranges bnd step.next)⟩

/-- A restriction, for example a version after deletions, inherits
the same orientation proof without any additional interval count. -/
theorem restricted_returns {P Q : Lax610153.Walks.System} (h : increasingReturns P)
    (sub : ∀ a b, Q a b → P a b) : increasingReturns Q :=
  fun n a b ha hb => h n a b (fun i hi => sub _ _ (ha i hi)) (fun i hi => sub _ _ (hb i hi))

end Lax610153Proofs
