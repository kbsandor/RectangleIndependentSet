import Lax610153Proofs.ReturnLinks
import Lax610153Proofs.ChildTwins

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

/-- The active links of this subdivision satisfy both hypotheses for coherence.
In particular interpolated times on different ports agree, even between events. -/
theorem child_coherent {J : Entry × Entry → Set ℝ}
    (matchCopies : PartialMatching (graphOf (links G) J (priorReading A) G.clockAt)) :
    Coherent (graphOf (links G) J (priorReading A) G.clockAt) := by
  apply coherent_if_shared matchCopies
  · exact fun _ h _ k e => (same_destination h.1 k.1 e).1
  intro z hz y hy e ne t _
  have clockEq := (same_destination hz.1 hy.1 e).2 ne
  change (A.m z.1.1).readPort z.1.2 t = (G.part z.2.1).m.readPort z.2.2 t
  rw [clockEq,hz.1.2.1]

/-- Physical hulls of all surviving arms give a coherent partial matching. -/
theorem coherent_transfer (keep : A.D ⊆ N.D) (marks : A.M ⊆ N.M)
    (bound : BaseIntervals G H) : ∃ J, Transfers G H J := by
  obtain ⟨J,h⟩ := return_intervals keep marks bound
  obtain ⟨fin,count⟩ := link_count keep marks G
  have banks (z) (hz : z ∈ links G) := (link_overlap keep marks hz).2.1
  have clocks (z) (hz : z ∈ links G) : Clock (priorReading A z.1) ∧ Clock (G.clockAt z.2) :=
    ⟨motion_port (A.valid _ hz.2.2.2.1) _,motion_port (G.ready _ hz.1).valid _⟩
  have apart (z) (hz : z ∈ links G) (y) (hy : y ∈ links G)
      (eq : physical z.1 = physical y.1) (ne : z ≠ y) : Disjoint (J z) (J y) := by
    have key := (banks z hz).symm.trans (eq.trans (banks y hy))
    exact (bound.disjoint _ (active_link hz) _ (active_link hy) key
      (fun e => ne (link_injective G hz hy e))).mono (h z hz).2.2.2 (h y hy).2.2.2
  have matchCopies := copy_matching banks apart clocks
  refine ⟨J,fin,count,?_,matchCopies,child_coherent matchCopies,?_⟩
  · intro z hz
    obtain ⟨hull,ne,sub,sub'⟩ := h z hz
    exact ⟨hull,ne,sub,sub',hull_time (clocks z hz).1 (clocks z hz).2 hull⟩
  intro C hc K hk u hu w hw tip
  have held := ((G.ready K hk).assigned hw).1
  obtain ⟨x,bx,inHost⟩ := held.2.2
  obtain ⟨i,hi,lab,_⟩ :=
    N.til.bases w held.1 held.2.1 x bx (G.host K) (G.parent K hk) inHost
  have old : past A C w := ⟨u,hu,tip⟩
  have hz : ((C,i),(K,i)) ∈ links G := ⟨hk,rfl,hi,hc,w,hw,lab,old⟩
  have portOld : i ∈ A.P C := (link_overlap keep marks hz).1.1.2
  have site : w.tip.rod.bar.level ∈ returning G ((C,i),(K,i)) :=
    ⟨w,⟨hw,lab,old⟩,rfl⟩
  have oldTime := (A.timed.schedule C hc).reads u hu i portOld (by rw [tip]; exact lab)
  rw [tip] at oldTime
  exact ⟨i,portOld,⟨hi,w,hw,lab⟩,lab,hz,_,(h _ hz).1.1 site,oldTime,child_reads hk hw hi lab⟩

theorem no_reused_copy (keep : A.D ⊆ N.D) (marks : A.M ⊆ N.M)
    (hz : z ∈ links G) (hy : y ∈ meetings G H) :
    z.2.2 ≠ y.1.2 ∧ z.2.2 ≠ y.2.2 := by
  have old := (link_overlap keep marks hz).1.1
  have marked : z.1.2 ∈ A.M := (A.portData _ old.1 _ old.2).1
  have ne : z.2.2 ≠ y.1.2 := fun e => hy.2.2.2.1 ((hz.2.1.trans e) ▸ marked)
  exact ⟨ne,fun e => ne (e.trans hy.2.2.1.symm)⟩

end Lax610153Proofs
