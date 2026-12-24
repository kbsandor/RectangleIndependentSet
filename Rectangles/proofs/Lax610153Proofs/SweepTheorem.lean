import Lax610153Proofs.PanelSweeps
import Lax610153Proofs.CutBound

/-!
# The panel geometry and provisional sweeps from the original input
-/
namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines
open Lax610153.Shapes Lax610153.ChainShapes
open Lax610153.Tiling Lax610153.Mixed Lax610153.Rotate Lax610153.Sectors Lax610153.Groups Lax610153.Patterns Lax610153.Atlas Lax610153.Orders Lax610153.Panels Lax610153.Banks Lax610153.Arms Lax610153.Fragments Lax610153.Ports Lax610153.PanelLemma Lax610153.Combs

variable {B R : Box ℝ} {D M : Set Rod} {E : Set Stroke}
variable {p : Point} {d : Dir} {i j k : Rod} {w : Stroke}
variable {F : Finset Cell} {L : Cell → Labels} {Q T : Cell} {e : Dir}
variable {C : Set Cell} {x t : ℝ}
variable {o l r : Point} {a : Dir} {v : Bool}
open Lax610153.Sweeps Lax610153.Schedules Lax610153.Transfer
variable {u : Stroke} {f : ℝ ≃o ℝ}
open Lax610153.Pieces
open Lax610153.Copies Lax610153.Provisional
variable {U : Set (Set Cell)} {P : Set Cell → Set Rod}

variable {ι : Type} [DecidableEq ι] {S : ι → Segment} {q : State ι}
variable {g : Rules ι} {d₀ : ℕ}

theorem stage_exists (size : proper B) (hd : 0 < d₀) (h : Recorded S B q D)
    (m : SpinesOf D M) (ne : M.Nonempty) (stop : Stopped S B g d₀ q) :
    ∃ E F L U P times read cuts, Stage S d₀ q B D M E F L U P times read cuts := by
  obtain ⟨E,done⟩ := draw_all h.diagram
  obtain ⟨F,L,c⟩ := plan_exists size h.diagram m done
  obtain ⟨U,P,times,read,cuts,til,timed,shapes⟩ := provisional_panels c ne
  refine ⟨E,F,L,U,P,times,read,cuts,c,til,timed,shapes,?_,?_⟩
  · intro C hc s side
    exact wall_free_bound h hd stop done.1 s (side.trans (til.tiling.boundary C hc))
  · exact fun _ hc t => moving_free_bound h hd stop c til timed hc t

theorem swept_from_input {A : Finset ι} (g : Rules ι)
    (size : proper B) (hd : 0 < d₀) (h : Free S A B) :
    ∃ q D M, Relation.ReflTransGen (Step S B g d₀) ⟨A,∅⟩ q ∧
      Recorded S B q D ∧ Stopped S B g d₀ q ∧ SpinesOf D M ∧
      Rod.bar '' (D \ M) = S '' ((A : Set ι) \ (q.free : Set ι)) ∧
      (M.Nonempty → ∃ E F L U P times read cuts, Stage S d₀ q B D M E F L U P times read cuts) := by
  obtain ⟨q,D,M,path,_,_,rec',stop,m,eq⟩ :=
    assigned_threshold g hd (record_initial h) spines_empty
  exact ⟨q,D,M,path,rec',stop,m,by simpa using eq,fun ne => stage_exists size hd rec' m ne stop⟩

end Lax610153Proofs
