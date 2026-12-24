import Lax610153Proofs.GeometricTransfer
import Lax610153Proofs.Assignments
import Lax610153Proofs.Recording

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

theorem layout_of_marked {D M : Set Rod} (size : proper B) (diagram : Diagram B D)
    (sp : SpinesOf D M) (ne : M.Nonempty) : ∃ N : Layout B, N.D = D ∧ N.M = M := by
  obtain ⟨E,done⟩ := draw_all diagram
  obtain ⟨F,L,c⟩ := plan_exists size diagram sp done
  obtain ⟨N,e,m,_⟩ := layout_exists c ne
  exact ⟨N,e,m⟩

/-- Restart at any positive threshold. The returned source, its recorded
drawing and its nonempty spine set can themselves be used at the next call. -/
theorem transfer_step [DecidableEq ι] (g : Rules ι) (hd : 0 < d)
    (prev : Recorded S B q A.D) (ne : A.M.Nonempty) :
    ∃ (r : State ι) (T : Source B), Relation.ReflTransGen (Step S B g d) q r ∧
    Recorded S B r T.D ∧ Stopped S B g d r ∧ A.D ⊆ T.D ∧ A.M ⊆ T.M ∧ T.M.Nonempty ∧
    Rod.bar '' (T.D \ T.M) = Rod.bar '' (A.D \ A.M) ∪ S '' ((q.free : Set ι) \ (r.free : Set ι)) ∧
    ∃ (N : Layout B) (G : Lax610153.Children.Family A N) (H : Entry → Set ℝ)
      (J L : Entry × Entry → Set ℝ), GeometricStep S r d G T H J L := by
  obtain ⟨r,D,M,path,keep,marks,h,stop,sp,teeth⟩ := assigned_threshold g hd prev A.plan.spines
  obtain ⟨N,eD,eM⟩ := layout_of_marked A.plan.size h.diagram sp (ne.mono marks)
  subst D M
  obtain ⟨G,T,H,J,L,res⟩ := geometric_transfer hd prev keep marks h stop teeth
  refine ⟨r,T,path,?_,stop,?_,?_,?_,?_,N,G,H,J,L,res⟩
  · rw [res.next.drawing]
    exact h
  · rw [res.next.drawing]
    exact keep
  · rw [res.next.marks]
    exact marks
  · rw [res.next.marks]
    exact ne.mono marks
  · rw [res.next.drawing,res.next.marks]
    exact teeth

/-- The empty drawing supplies the first threshold. As in the panel bound,
at least one marked spine is needed to charge the whole frame. -/
theorem initial_transfer_source [DecidableEq ι] {U : Finset ι} (size : proper B)
    (g : Rules ι) (hd : 0 < d) (input : Free S U B) :
    ∃ r D M, Relation.ReflTransGen (Step S B g d) ⟨U,∅⟩ r ∧ Recorded S B r D ∧
    Stopped S B g d r ∧ SpinesOf D M ∧ (M.Nonempty →
      ∃ A : Source B, A.D = D ∧ A.M = M ∧ previousSize A ≤ 104 * M.ncard) := by
  obtain ⟨r,D,M,path,_,_,h,stop,sp,_⟩ := assigned_threshold g hd (record_initial input) spines_empty
  refine ⟨r,D,M,path,h,stop,sp,fun ne => ?_⟩
  obtain ⟨N,eD,eM⟩ := layout_of_marked size h.diagram sp ne
  subst D M
  obtain ⟨A,e,f,k,j,_,_⟩ := initial_source N
  refine ⟨A,e,f,?_⟩
  rw [previousSize,j,f,k]
  have := N.til.count
  have := N.til.losses
  omega

end Lax610153Proofs
