import Lax610153.Subdivision
import Lax610153Proofs.PartEvents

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
open Lax610153.Subdivision

variable {B R : Cell} {A : Source B} {N : Layout B} {C K : Set Cell} {w u : Stroke} {x t : ℝ} {i j : Rod}
variable {s : Slot} {I : Set Slot} {Q : Set Cell} {m : Motion}

theorem held_base (hk : K ∈ N.U) (hw : w ∈ carried N.M N.E K)
    (hi : i ∈ N.P K) (lab : i.label = w.tip.rod.label) :
    (!sideOf w) = i.bar.vertical ∧ AtBase N.M w.tip.rod i.bar.level ∧
    supported w.tip i.bar.level (area K) := by
  obtain ⟨h,iw,x,bx,hx⟩ := hw
  obtain ⟨k,hk',eq,_,same⟩ := N.til.bases w h iw x bx K hk hx
  have marked := (N.til.portData _ hk _ hi).1
  have unique := N.plan.spines.labels (N.til.portData _ hk _ hk').1 marked (eq.trans lab.symm)
  subst k
  have dir := tooth_direction N.plan.spines ⟨in_plan N.plan h,iw⟩ marked lab.symm
  have coordEq := (along_cross same).resolve_left fun hh => dir hh.1.symm
  exact ⟨(Bool.eq_not_of_ne (Ne.symm dir)).symm,coordEq ▸ bx,coordEq ▸ hx⟩

theorem previous_fit (marks : A.M ⊆ N.M) (hc : C ∈ A.U)
    (hw : w ∈ carried N.M N.E K) (bx : AtBase N.M w.tip.rod x) (old : past A C w) :
    (A.m C).fits w x := by
  obtain ⟨u,⟨hu,iu,y,by',hy⟩,eq⟩ := old
  have fit := A.fits C hc u hu iu y by' hy
  have by'' : AtBase N.M w.tip.rod y := by
    rw [← eq]
    obtain ⟨b,i,hi,e,t⟩ := by'
    exact ⟨b,i,marks hi,e,t⟩
  have same := (base_unique N.plan.diagram N.plan.spines
    (show w.tip.rod ∈ N.D \ N.M from ⟨in_plan N.plan hw.1,hw.2.1⟩)).unique by'' bx
  have : y = x := along_injective _ same
  subst y
  cases m : A.m C <;> rw [m] at fit <;>
    simpa only [Motion.fits, sideOf, baseCoord, tipHeight, eq] using fit

theorem sliced_fit (hk : K ∈ N.U) (hw : w ∈ holds N K s)
    (bx : AtBase N.M w.tip.rod x) : (slice N K s).fits w x := by
  obtain ⟨⟨h,iw,y,by',hy⟩,time⟩ := hw
  have same := (base_unique N.plan.diagram N.plan.spines
    (show w.tip.rod ∈ N.D \ N.M from ⟨in_plan N.plan h,iw⟩)).unique by' bx
  have : y = x := along_injective _ same
  subst y
  exact part_fits (N.valid K hk) (arm_base_inside N.plan h iw bx)
    (N.fits K hk w h iw x bx hy) time

/-- A pair of actual port events fixes the transverse axis in a straight sweep
and the signed origin in a bent sweep. -/
theorem shared_arm_axes (marks : A.M ⊆ N.M) (hk : K ∈ N.U)
    (p : fromPort A N K s i C) :
    ∃ w, (!sideOf w) = i.bar.vertical ∧
      (A.m C).fits w i.bar.level ∧ (slice N K s).fits w i.bar.level := by
  obtain ⟨hi,hc,w,hw,lab,old⟩ := p
  obtain ⟨dir,bx,_⟩ := held_base hk hw.1 hi lab
  exact ⟨w,dir,previous_fit marks hc hw.1 bx old,sliced_fit hk hw bx⟩

theorem part_times (m : Motion) (s : Slot) :
    (m.part s.1 s.2).time = m.time ∧ (m.part s.1 s.2).readPort = m.readPort := by
  cases m <;> exact ⟨rfl,rfl⟩

theorem part_distinct (hk : K ∈ N.U) (s : Slot) :
    Set.InjOn (slice N K s).time (holds N K s) := by
  rw [slice, (part_times (N.m K) s).1]
  exact (N.timed.schedule K hk).distinct.mono (fun _ h => h.1)

end Lax610153Proofs
