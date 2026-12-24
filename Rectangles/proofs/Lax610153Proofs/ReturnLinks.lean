import Lax610153Proofs.SourceOverlay
import Lax610153.Refinement
import Lax610153Proofs.ChildBanks
import Lax610153Proofs.BaseHulls
import Lax610153Proofs.MissCount
import Lax610153Proofs.FitCuts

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
open Lax610153.Subdivision Lax610153.Children Lax610153.Refinement

variable {B R : Cell} {A : Source B} {N : Layout B} {C K : Set Cell} {w u : Stroke} {x t : ℝ} {i j : Rod}
variable {s : Slot} {I : Set Slot} {Q : Set Cell} {m : Motion}
variable {p r : Child} {G : Lax610153.Children.Family A N}
variable {z y : Entry × Entry} {H : Entry → Set ℝ}

theorem base_intervals (G : Lax610153.Children.Family A N) :
    ∃ H, BaseIntervals G H := by
  obtain ⟨H,h,apart⟩ := child_hulls G
  refine ⟨H,fun z hz => ⟨(h z hz).1,(h z hz).2.1,(h z hz).2.2.1⟩,?_⟩
  intro z hz y hy eq ne
  exact apart z hz y hy ((child_bank hz.1 hz.2).symm.trans
    (eq.trans (child_bank hy.1 hy.2))) ne

theorem active_link (h : z ∈ links G) : z.2 ∈ entries G.U G.ports := by
  obtain ⟨hc,_,hi,_,w,hw,lab,_⟩ := h
  exact ⟨hc,hi,w,hw,lab⟩

theorem same_destination (hz : z ∈ links G) (hy : y ∈ links G)
    (e : z.2.1 = y.2.1) : z.1.1 = y.1.1 ∧
      (z.2 ≠ y.2 → (G.part z.2.1).m.readPort = (A.m z.1.1).readPort) := by
  have h : feeds A N (G.host z.2.1) (G.part z.2.1) y.2.2 y.1.1 := by
    rw [e]
    exact hy.2.2
  obtain ⟨eq,order⟩ := (G.ready _ hz.1).shared _ _ _ _ hz.2.2 h
  exact ⟨eq,fun ne => order (fun same => ne (Prod.ext e same))⟩

theorem link_injective (G : Lax610153.Children.Family A N) :
    Set.InjOn Prod.snd (links G) := by
  intro z hz y hy eq
  have rod := hz.2.1.trans ((congrArg Prod.snd eq).trans hy.2.1.symm)
  exact Prod.ext (Prod.ext (same_destination hz hy (congrArg Prod.fst eq)).1 rod) eq

theorem link_overlap (keep : A.D ⊆ N.D) (marks : A.M ⊆ N.M) (hz : z ∈ links G) :
    (z.1,(G.host z.2.1,z.2.2)) ∈ overlaps A.U A.P N.U N.P ∧
    physical z.1 = physical z.2 ∧ (returning G z).Nonempty ∧
    returning G z ⊆ interior (port z.1.1 z.1.2) ∩ G.bases z.2 := by
  rcases z with ⟨⟨C,i⟩,K,j⟩
  obtain ⟨hk,ij,hj,hc,w,hw,lab,old⟩ := hz
  change i = j at ij
  subst i
  have s := G.ready _ hk
  have p := past_site keep marks hc (G.parent _ hk) hj (s.assigned hw).1 lab old
  refine ⟨p.1,p.1.2.2.1.trans (child_bank hk ⟨hj,w,hw,lab⟩).symm,
    ⟨_,w,⟨hw,lab,old⟩,rfl⟩,?_⟩
  rintro t ⟨u,⟨hu,lab',before⟩,rfl⟩
  exact ⟨(past_site keep marks hc (G.parent _ hk) hj (s.assigned hu).1 lab' before).2.1.1,
    u,⟨hu,lab'⟩,rfl⟩

theorem link_count (keep : A.D ⊆ N.D) (marks : A.M ⊆ N.M)
    (G : Lax610153.Children.Family A N) :
    (links G).Finite ∧ (links G).ncard ≤ 2 * G.U.ncard := by
  obtain ⟨fin,count⟩ := child_entries G
  refine ⟨((source_entries A).1.prod fin).subset (fun _ h =>
    ⟨(link_overlap keep marks h).1.1,active_link h⟩),
    (Set.ncard_le_ncard_of_injOn Prod.snd (fun _ h => active_link h)
      (link_injective G) fin).trans count⟩

theorem within_hull {S I J : Set ℝ} (h : Hull S I) (sub : S ⊆ J)
    (closed : J.OrdConnected) : I ⊆ J := by
  rcases h.2 with rfl | ⟨l,hl,r,hr,_,rfl⟩
  · exact Set.empty_subset _
  · exact closed.out (sub hl) (sub hr)

theorem hull_connected {S I : Set ℝ} (h : Hull S I) : I.OrdConnected := by
  rcases h.2 with rfl | ⟨_,_,_,_,_,rfl⟩
  · exact Set.ordConnected_empty
  · exact Set.ordConnected_Icc

theorem return_intervals (keep : A.D ⊆ N.D) (marks : A.M ⊆ N.M)
    (bound : BaseIntervals G H) :
    ∃ J : Entry × Entry → Set ℝ, ∀ z ∈ links G, Hull (returning G z) (J z) ∧
      (J z).Nonempty ∧ J z ⊆ interior (port z.1.1 z.1.2) ∧ J z ⊆ H z.2 := by
  have build (z) (hz : z ∈ links G) : ∃ I, Hull (returning G z) I ∧ I.Nonempty ∧
      I ⊆ interior (port z.1.1 z.1.2) ∧ I ⊆ H z.2 := by
    obtain ⟨link,_,any,sub⟩ := link_overlap keep marks hz
    have fin : (returning G z).Finite := by
      apply Set.Finite.image
      exact (drawn_info N.plan.done.1).1.subset
        (fun _ hw => ((G.ready _ hz.1).assigned hw.1).1.1)
    obtain ⟨I,hull⟩ := finite_hull fin
    have old : (interior (port z.1.1 z.1.2)).OrdConnected := by
      obtain ⟨l,r,_,e⟩ := (A.portData _ link.1.1 _ link.1.2).2
      rw [e,interior_Icc]
      exact Set.ordConnected_Ioo
    have cur := (bound.bounds _ (active_link hz)).1
    exact ⟨I,hull,any.mono hull.1,within_hull hull (fun _ h => (sub h).1) old,
      within_hull hull (fun _ h => cur.1 (sub h).2) (hull_connected cur)⟩
  choose! J h using build
  exact ⟨J,h⟩

end Lax610153Proofs
