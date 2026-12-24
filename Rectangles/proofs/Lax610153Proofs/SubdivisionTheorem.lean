import Lax610153Proofs.Collect
import Lax610153Proofs.OneSource
import Lax610153Proofs.TwoSources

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
open Lax610153.Subdivision Lax610153.Children

variable {B R : Cell} {A : Source B} {N : Layout B} {C K : Set Cell} {w u : Stroke} {x t : ℝ} {i j : Rod}
variable {s : Slot} {I : Set Slot} {Q : Set Cell} {m : Motion}
variable {p r : Child} {G : Lax610153.Children.Family A N}

variable {ι : Type} {S : ι → Segment} {q q' : State ι}

/-- Split at the actual gaps, then resolve two sources by intersecting
their port rectangles with those of the new slice. -/
theorem subdivision_exists (h : Recorded S B q A.D)
    (keep : A.D ⊆ N.D) (marks : A.M ⊆ N.M)
    (teeth : Rod.bar '' (N.D \ N.M) =
      Rod.bar '' (A.D \ A.M) ∪ S '' ((q.free : Set ι) \ (q'.free : Set ι))) :
    Nonempty (Lax610153.Children.Family A N) := by
  apply collect_children keep marks
  intro K hk I pi s hs
  by_cases one : ∀ i C j Q, fromPort A N K s i C → fromPort A N K s j Q → i = j
  · exact one_port hk pi hs one
  push Not at one
  obtain ⟨i,C,j,Q,a,b,diff⟩ := one
  have allArms := both_old h keep marks teeth hk pi hs a b diff
  by_cases same : C = Q
  · subst Q
    exact shared_source marks hk pi hs a b diff fun w hw =>
      (allArms w hw).elim And.right And.right
  exact two_sources marks hk a b diff same allArms (pi.single s hs)

/-- A retiling introduces no additional missed arm. -/
theorem preserve_arms (G : Lax610153.Children.Family A N) :
    {w ∈ N.E | w.tip.rod ∉ N.M ∧ ¬∃ C ∈ G.U, w ∈ (G.part C).arms} =
      missed N.M N.E N.U := by
  ext w
  constructor
  · rintro ⟨hw,iw,none⟩
    refine ⟨hw,iw,?_⟩
    rintro ⟨x,bx,K,hk,held⟩
    obtain ⟨C,hc,_,h⟩ := G.retain K hk w ⟨hw,iw,x,bx,held⟩
    exact none ⟨C,hc,h⟩
  · rintro ⟨hw,iw,none⟩
    refine ⟨hw,iw,?_⟩
    rintro ⟨C,hc,inC⟩
    obtain ⟨x,bx,held⟩ := ((G.ready C hc).assigned inC).1.2.2
    exact none ⟨x,bx,_,G.parent C hc,held⟩

end Lax610153Proofs
