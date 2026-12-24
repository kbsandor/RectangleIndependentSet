import Lax610153Proofs.BoundedTransfer
import Lax610153Proofs.ChildFree
import Lax610153Proofs.ChildComplexity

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

theorem update_count (next : Next G T) (tr : Transfers G H J) (pr : Pairings G H L) :
    previousSize T + (links G).ncard + (meetings G H).ncard ≤
      476 * previousSize A + 28624 * T.M.ncard := by
  rw [previousSize,previousSize,next.exceptions,next.groups,next.marks]
  have := G.count
  have := tr.count
  have := pr.count
  have := N.til.count
  have := N.til.losses
  omega

/-- Transfer from an arbitrary previous source to the restarted tiling.
The hypothesis on teeth is supplied by assigned_threshold. -/
theorem geometric_transfer [DecidableEq ι] (hd : 0 < d)
    (prev : Recorded S B q A.D) (keep : A.D ⊆ N.D) (marks : A.M ⊆ N.M)
    (now : Recorded S B r' N.D) (stop : Stopped S B g d r')
    (teeth : Rod.bar '' (N.D \ N.M) =
      Rod.bar '' (A.D \ A.M) ∪ S '' ((q.free : Set ι) \ (r'.free : Set ι))) :
    ∃ (G : Lax610153.Children.Family A N) (T : Source B) (H : Entry → Set ℝ) (J L : Entry × Entry → Set ℝ), GeometricStep S r' d G T H J L := by
  obtain ⟨G⟩ := subdivision_exists prev keep marks teeth
  obtain ⟨T,next⟩ := next_source G
  obtain ⟨H,h⟩ := base_intervals G
  obtain ⟨J,tr⟩ := coherent_transfer keep marks h
  obtain ⟨L,pr⟩ := refined_pairings h
  obtain ⟨R,old⟩ := source_ranges A
  obtain ⟨V,ranges⟩ := bounded_from_old keep marks h tr pr old
  refine ⟨G,T,H,J,L,next,h,tr,pr,⟨R,V,ranges⟩,
    fun _ _ _ _ => exclusive_use keep marks,?_,?_,?_,update_count next tr pr⟩
  · rw [next.groups,next.marks,next.strokes]
    intro C hc
    exact ⟨(child_complexity hc).1,(child_complexity hc).2,child_protrusions hc⟩
  · rw [next.groups]
    exact fun _ hc => (child_free now hd stop hc).1
  · rw [next.groups,next.motions]
    exact fun _ hc => (child_free now hd stop hc).2

/-- Every old arm supported again in a child is matched at its actual
two event times, expressed using the next source's own ports. -/
theorem supported_transfer (step : GeometricStep S q d G T H J L)
    (hc : C ∈ A.U) (hk : K ∈ T.U)
    (hu : u ∈ carried A.M A.E C) (hw : w ∈ carried T.M T.E K) (eq : u.tip = w.tip) :
    ∃ i ∈ A.P C, i ∈ T.P K ∧ i.label = w.tip.rod.label ∧
      graphOf (links G) J (priorReading A) G.clockAt
        ((C,i),(A.m C).time u) ((K,i),(T.m K).time w) := by
  have mem : w ∈ (G.part K).arms := by rw [← step.next.arms K hk]; exact hw
  rw [step.next.groups] at hk
  rw [step.next.ports,step.next.motions]
  exact step.transfer.actual _ hc _ hk _ hu _ mem eq

end Lax610153Proofs
