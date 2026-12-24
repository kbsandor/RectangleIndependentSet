import Lax610153.Update
import Lax610153Proofs.RefinedArms
import Lax610153Proofs.BoundarySeparation
import Lax610153Proofs.SubdivisionTheorem
import Lax610153Proofs.Mounted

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

theorem initial_source (N : Layout B) : ∃ A : Source B,
    A.D = N.D ∧ A.M = N.M ∧ A.E = N.E ∧ A.U = N.U ∧ A.P = N.P ∧ A.m = N.m := by
  have t := N.til
  exact ⟨⟨N.D,N.M,N.E,N.F,N.L,N.U,N.P,N.m,N.plan,
    t.tiling.finite,t.tiling.inside,t.tiling.cover,t.tiling.disjoint,t.clear,t.portCount,
    fun C hc i hi => ⟨(t.portData _ hc _ hi).1,(t.portData _ hc _ hi).2.1⟩,
    entries_apart t,fun _ hw iw _ bx _ hc h => support_physical N.plan t hw iw bx hc h,
    N.timed,N.valid,N.region,N.fits⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem same_missed (G : Lax610153.Children.Family A N) :
    missed N.M N.E G.U = missed N.M N.E N.U := by
  rw [← preserve_arms G]
  ext w
  constructor
  · rintro ⟨hw,iw,miss⟩
    refine ⟨hw,iw,?_⟩
    rintro ⟨C,hc,mem⟩
    rw [← carried_eq hc] at mem
    obtain ⟨x,bx,held⟩ := mem.2.2
    exact miss ⟨x,bx,C,hc,held⟩
  · rintro ⟨hw,iw,miss⟩
    refine ⟨hw,iw,?_⟩
    rintro ⟨x,bx,C,hc,held⟩
    exact miss ⟨C,hc,by rw [← carried_eq hc]; exact ⟨hw,iw,x,bx,held⟩⟩

/-- The subdivision is itself a legal previous tiling. No original-tile
grouping hypothesis is imposed on these new panels. -/
theorem next_source (G : Lax610153.Children.Family A N) :
    ∃ T : Source B, Next G T := by
  have base (w) (hw : w ∈ N.E) (iw : w.tip.rod ∉ N.M) (x) (bx : AtBase N.M w.tip.rod x)
      (C) (hc : C ∈ G.U) (h : supported w.tip x (area C)) :
      ∃ i ∈ G.ports C, i.label = w.tip.rod.label ∧ w.tip.rod.bar.level ∈ interior (port C i) ∧
        physical (C,i) = (i,w.tip.high) :=
    child_base_witness hc (by rw [← carried_eq hc]; exact ⟨hw,iw,x,bx,h⟩)
  have sub (C) (hc : C ∈ G.U) : area C ⊆ boxSet B :=
    (child_subset hc).trans (N.til.tiling.inside _ (G.parent _ hc))
  have clear (C) (hc : C ∈ G.U) : Disjoint (interior (area C)) (drawing N.M) :=
    (N.til.clear _ (G.parent _ hc)).mono_left (interior_mono (child_subset hc))
  have fit (C) (hc : C ∈ G.U) (w) (hw : w ∈ N.E) (iw : w.tip.rod ∉ N.M)
      (x) (bx : AtBase N.M w.tip.rod x) (held : supported w.tip x (area C)) :
      (G.part C).m.fits w x :=
    (G.ready C hc).fits w (by rw [← carried_eq hc]; exact ⟨hw,iw,x,bx,held⟩) x bx
  exact ⟨⟨N.D,N.M,N.E,N.F,N.L,G.U,G.ports,fun C => (G.part C).m,N.plan,
      G.finite,sub,G.cover,G.apart,clear,fun _ hc => child_port_count hc,
      fun _ hc _ hi => ⟨(N.til.portData _ (G.parent _ hc) _ hi.1).1,child_interval hc hi⟩,
      child_separate G,base,refined_timed G,fun _ hc => (G.ready _ hc).valid,
      fun _ hc => (G.boxes _ hc).2.2.2.2.symm,fit⟩,
    rfl,rfl,rfl,rfl,rfl,rfl,fun _ hc => carried_eq hc,same_missed G⟩

end Lax610153Proofs
