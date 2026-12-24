import Lax610153.Deletions
import Lax610153Proofs.AssignedCount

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
variable {G : Lax610153.Children.Family A N}
variable {z y : Entry × Entry} {H : Entry → Set ℝ}
variable {ι : Type} {S : ι → Segment} {q r' : State ι} {g : Rules ι} {d : ℕ}
variable {J L : Entry × Entry → Set ℝ} {T : Source B}

open Lax610153.Walks
variable {R' V : Ranges} {P : Lax610153.Walks.System}

open Lax610153.Required
open Lax610153.Intervals
variable {D D' : Set Arc} {e e' : Arc} {a c : Tick}
open Lax610153.Orientation
open Lax610153.Availability Lax610153.Deletions
open scoped Classical
variable {m s b : ℕ} {U U' : Systems m} {X : ListOfWalks m} {p : Scores m}
variable {winner : Tick → Fin m} {α : Type} [LinearOrder α] {Z : Tests m s α}

/-- Each chargeable tooth is represented on the directed fresh system
itself. Its two actual copies may therefore be fixed before any choices
of priorities or return shifts. -/
theorem eligible_event (prev : Recorded S B q A.D) (keep : A.D ⊆ T.D) (marks : A.M ⊆ T.M)
    (teeth : Rod.bar '' (T.D \ T.M) =
      Rod.bar '' (A.D \ A.M) ∪ S '' ((q.free : Set ι) \ (r'.free : Set ι)))
    (step : GeometricStep S r' d G T H J L) (V : Ranges) (j : Rod)
    (elig : j ∈ eligible A T) : represented T V (fresh G H L V) j := by
  obtain ⟨hj,freshRod,ok⟩ := elig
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
  exact add_required step hj.1 hj.2 ok hi new lab.symm

theorem fix_events {E : Lax610153.Walks.System} (h : ∀ j ∈ eligible A T, represented T V E j) :
    ∃ left right : Rod → Tick, ∀ j ∈ eligible A T,
      E (left j) (right j) ∧ ∀ P : Lax610153.Walks.System, P (left j) (right j) → represented T V P j := by
  have each (j : Rod) : ∃ x y, j ∈ eligible A T →
      E x y ∧ ∀ P : Lax610153.Walks.System, P x y → represented T V P j := by
    by_cases e : j ∈ eligible A T
    · obtain ⟨i,hi,lab,C,hc,K,hk,w,hw,u,hu,ew,eu,pair⟩ := h j e
      exact ⟨_,_,fun _ => ⟨pair,fun _ edge => ⟨i,hi,lab,C,hc,K,hk,w,hw,u,hu,ew,eu,edge⟩⟩⟩
    · exact ⟨(⟨∅,0⟩,false),(⟨∅,0⟩,true),fun h => (e h).elim⟩
  choose left right hit using each
  exact ⟨left,right,hit⟩

end Lax610153Proofs
