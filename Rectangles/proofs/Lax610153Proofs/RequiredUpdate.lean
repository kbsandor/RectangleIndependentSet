import Lax610153Proofs.KeepTeeth
import Lax610153Proofs.UpdateTheorem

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

theorem represented_mono {E : Lax610153.Walks.System}
    (sub : ∀ a b, P a b → E a b) (h : represented T V P j) : represented T V E j := by
  obtain ⟨i,hi,e,C,hc,K,hk,w,hw,u,hu,ew,eu,p⟩ := h
  exact ⟨i,hi,e,C,hc,K,hk,w,hw,u,hu,ew,eu,sub _ _ p⟩

/-- The first common system after a restart. Any previously represented
tooth and any newly introduced tooth are represented unless discarded.
There is no assumption on the number or on the lengths of the old walks. -/
theorem update_required (prev : Recorded S B q A.D) (keep : A.D ⊆ T.D) (marks : A.M ⊆ T.M)
    (teeth : Rod.bar '' (T.D \ T.M) =
      Rod.bar '' (A.D \ A.M) ∪ S '' ((q.free : Set ι) \ (r'.free : Set ι)))
    (step : GeometricStep S r' d G T H J L)
    (range : Within A.U A.P (carried A.M A.E) A.m (fun z => port z.1 z.2) R')
    (old : Paired P) :
    ∃ (V : Ranges) (P' : Lax610153.Walks.System),
      P' = joined (change G J R' V) P (fresh G H L V) ∧ Bounded G H J L R' V ∧
      Within T.U T.P (carried T.M T.E) T.m (fun z => port z.1 z.2) V ∧ Paired P' ∧
      Projects (change G J R' V) ∧
      (∀ j, represented A R' P j → j ∉ discarded T → represented T V P' j) ∧
      (∀ j ∈ T.D \ T.M, j ∉ A.D → j ∉ discarded T → represented T V P' j) := by
  have k := keep
  have m := marks
  rw [step.next.drawing] at k
  rw [step.next.marks] at m
  obtain ⟨V,bnd⟩ := bounded_from_old k m step.hulls step.transfer step.pairing range
  obtain ⟨proj,join⟩ := walk_update step bnd
  refine ⟨V,_,rfl,bnd,retain_ranges bnd step.next,join _ old,proj,?_,?_⟩
  · intro j h ok
    exact represented_mono (fun _ _ p => Or.inl p) (keep_required step keep marks h ok)
  · intro j hj freshRod ok
    obtain ⟨i,hi,lab,_⟩ := T.plan.spines.tooth j hj.1
    have new : i ∉ A.M := by
      intro before
      obtain ⟨C,_,w,hw,e⟩ := both_arms hj.1 hj.2 ok true
      obtain ⟨x,bx,_⟩ := hw.2.2
      obtain ⟨_,_,u,hu,eu⟩ := past_tooth prev A.plan T.plan keep marks teeth hw.1 hw.2.1 bx
        before (by rw [e]; exact lab.symm)
      have mem := in_plan A.plan hu
      rw [eu,e] at mem
      exact freshRod mem
    exact represented_mono (fun _ _ p => Or.inr (Or.inl p))
      (add_required step hj.1 hj.2 ok hi new lab.symm)

end Lax610153Proofs
