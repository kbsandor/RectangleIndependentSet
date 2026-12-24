import Lax610153Proofs.NextSource
import Lax610153Proofs.NewMeetings
import Lax610153Proofs.ChooseRanges
import Lax610153Proofs.Stamp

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

theorem interior_hull (h : BaseIntervals G H) {z : Entry} (hz : z ∈ entries G.U G.ports) :
    H z ⊆ interior (port z.1 z.2) := by
  apply within_hull (h.bounds z hz).1 (child_ports hz.1 hz.2).1
  obtain ⟨_,_,_,e⟩ := child_interval hz.1 hz.2
  rw [e,interior_Icc]
  exact Set.ordConnected_Ioo

/-- The old indexing, including any dummy copy, may be supplied by the
preceding step. Neither the labels of its copies nor their ranges change. -/
theorem bounded_from_old (keep : A.D ⊆ N.D) (marks : A.M ⊆ N.M)
    (h : BaseIntervals G H) (tr : Transfers G H J) (pr : Pairings G H L)
    {R : Ranges}
    (old : Within A.U A.P (carried A.M A.E) A.m (fun z => port z.1 z.2) R) :
    ∃ V, Bounded G H J L R V := by
  obtain ⟨V,cur⟩ := child_ranges G
  have atNew (z : Entry) (hz : z ∈ entries G.U G.ports) (x : ℝ) (hx : x ∈ H z) :
      live G.U G.ports V (z,G.clockAt z x) :=
    ⟨hz,cur.readings z hz x (interior_subset ((h.bounds z hz).2.2 hx))⟩
  have lin : ∀ x y, graphOf (links G) J (priorReading A) G.clockAt x y →
      live A.U A.P R x ∧ live G.U G.ports V y := by
    rintro ⟨a,t⟩ ⟨b,u⟩ ⟨e,v,hv,eq,eq'⟩
    change priorReading A a v = t at eq
    change G.clockAt b v = u at eq'
    subst t u
    have entry := (link_overlap keep marks e).1.1
    obtain ⟨_,_,before,after,_⟩ := tr.intervals _ e
    exact ⟨⟨entry,old.readings a entry v (interior_subset (before hv))⟩,
      atNew b (active_link e) v (after hv)⟩
  have pin : ∀ x y, graphOf (meetings G H) L G.clockAt G.clockAt x y →
      live G.U G.ports V x ∧ live G.U G.ports V y := by
    rintro ⟨a,t⟩ ⟨b,u⟩ ⟨e,v,hv,eq,eq'⟩
    change G.clockAt a v = t at eq
    change G.clockAt b v = u at eq'
    subst t u
    have both := (pr.intervals _ e).2.1 hv
    exact ⟨atNew a e.1 v both.1,atNew b e.2.1 v both.2⟩
  exact ⟨V,old,cur,lin,pin,stamp_matching old.injective cur.injective lin tr.matching,
    stamp_coherent R V tr.coherent,stamp_matching cur.injective cur.injective pin pr.matching⟩

theorem retain_ranges {R V : Ranges} (range : Bounded G H J L R V) (next : Next G T) :
    Within T.U T.P (carried T.M T.E) T.m (fun z => port z.1 z.2) V := by
  have eq (C) (hc : C ∈ G.U) : carried N.M N.E C = (G.part C).arms := carried_eq hc
  rw [next.groups,next.ports,next.marks,next.strokes,next.motions]
  have cur := range.current
  refine ⟨cur.range,?_,?_,cur.tails,cur.injective⟩
  · intro C hc
    rw [eq C hc]
    exact cur.events C hc
  · intro z hz t ht
    exact cur.readings z hz t ((child_ports hz.1 hz.2).2.1 ht)

end Lax610153Proofs
