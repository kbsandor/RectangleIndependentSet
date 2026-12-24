import Lax610153.Required
import Lax610153Proofs.WalkUpdate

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

theorem discarded_count (step : GeometricStep S q d G T H J L) :
    (discarded T).Finite ∧ (discarded T).ncard ≤ 64 * T.M.ncard := by
  have fin : (missed T.M T.E T.U).Finite :=
    (drawn_info T.plan.done.1).1.subset (fun _ h => h.1)
  refine ⟨fin.image _, (Set.ncard_image_le fin).trans ?_⟩
  rw [step.next.exceptions,step.next.marks]
  exact N.til.losses

theorem both_arms (hj : j ∈ T.D) (tooth : j ∉ T.M) (ok : j ∉ discarded T) (a : Bool) :
    ∃ C ∈ T.U, ∃ w ∈ carried T.M T.E C, w.tip = ⟨j,a⟩ := by
  have tip : (⟨j,a⟩ : Tip) ∈ Stroke.tip '' T.E := by rw [T.plan.done.2]; exact hj
  obtain ⟨w,hw,eq⟩ := tip
  have ne : w.tip.rod ∉ T.M := by rw [eq]; exact tooth
  have held : ∃ x, AtBase T.M w.tip.rod x ∧ ∃ C ∈ T.U, supported w.tip x (area C) := by
    by_contra bad
    exact ok ⟨w,⟨hw,ne,bad⟩,congrArg Tip.rod eq⟩
  obtain ⟨x,bx,C,hc,h⟩ := held
  exact ⟨C,hc,w,⟨hw,ne,x,bx,h⟩,eq⟩

theorem keep_required (step : GeometricStep S q d G T H J L)
    (keep : A.D ⊆ T.D) (marks : A.M ⊆ T.M)
    (old : represented A R' P j) (ok : j ∉ discarded T) :
    represented T V (moved (change G J R' V) P) j := by
  obtain ⟨i,hi,lab,C,hc,K,hk,u,hu,w,hw,eqU,eqW,pair⟩ := old
  have hj := keep (in_plan A.plan hu.1)
  rw [eqU] at hj
  have tooth : j ∉ T.M := by
    intro jm
    have eq := T.plan.spines.labels (marks hi) jm lab
    subst j
    exact hu.2.1 (by rw [eqU]; exact hi)
  obtain ⟨Q,hq,v,hv,eqV⟩ := both_arms hj tooth ok true
  obtain ⟨Y,hy,z,hz,eqZ⟩ := both_arms hj tooth ok false
  obtain ⟨i',hi',_,lab',f⟩ := supported_transfer step hc hq hu hv (eqU.trans eqV.symm)
  obtain ⟨i'',hi'',_,lab'',g⟩ := supported_transfer step hk hy hw hz (eqW.trans eqZ.symm)
  rw [eqV] at lab'
  rw [eqZ] at lab''
  have same := A.plan.spines.labels (A.portData C hc _ hi').1 hi (lab'.trans lab.symm)
  have same' := A.plan.spines.labels (A.portData K hk _ hi'').1 hi (lab''.trans lab.symm)
  subst i' i''
  refine ⟨i,marks hi,lab,Q,hq,Y,hy,v,hv,z,hz,eqV,eqZ,_,_,?_,?_,pair⟩
  · exact ⟨_,_,f,rfl,rfl⟩
  · exact ⟨_,_,g,rfl,rfl⟩

theorem add_required (step : GeometricStep S q d G T H J L)
    (hj : j ∈ T.D) (tooth : j ∉ T.M) (ok : j ∉ discarded T)
    (hi : i ∈ T.M) (new : i ∉ A.M) (lab : i.label = j.label) :
    represented T V (fresh G H L V) j := by
  obtain ⟨C,hc,w,hw,ew⟩ := both_arms hj tooth ok true
  obtain ⟨K,hk,u,hu,eu⟩ := both_arms hj tooth ok false
  refine ⟨i,hi,lab,C,hc,K,hk,w,hw,u,hu,ew,eu,?_⟩
  rw [step.next.arms _ hc] at hw
  rw [step.next.arms _ hk] at hu
  rw [step.next.groups] at hc hk
  rw [step.next.marks] at hi
  have edge := (step.pairing.actual C hc K hk w hw u hu (by rw [ew,eu])
    (by rw [ew]) (by rw [eu]) i hi new (by rw [ew]; exact lab)).2.2
  unfold eventCopy
  rw [step.next.motions]
  exact ⟨_,_,edge,rfl,rfl⟩

end Lax610153Proofs
