import Lax610153Proofs.CoherentTransfer
import Lax610153Proofs.MeetingBounds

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

theorem refined_pairings (h : BaseIntervals G H) :
    ∃ J, Pairings G H J := by
  have hulls (z) (hz : z ∈ meetings G H) :
      ∃ I, Hull (paired G z) I ∧ I ⊆ H z.1 ∩ H z.2 := by
    have fin : (paired G z).Finite := by
      apply ((drawn_info N.plan.done.1).1.image (fun w => w.tip.rod.bar.level)).subset
      rintro t ⟨w,hw,_,_,_,_,_,_,rfl⟩
      exact ⟨w,((G.ready _ hz.1.1).assigned hw).1.1,rfl⟩
    have sub : paired G z ⊆ H z.1 ∩ H z.2 := by
      rintro t ⟨w,hw,u,hu,rod,_,_,lab,rfl⟩
      have eq := hz.2.2.1
      have lab' := (congrArg Rod.label eq.symm).trans (lab.trans (congrArg Rod.label rod))
      exact ⟨(h.bounds _ hz.1).1.1 ⟨w,⟨hw,lab⟩,rfl⟩,
        (h.bounds _ hz.2.1).1.1 ⟨u,⟨hu,lab'⟩,congrArg (fun i => i.bar.level) rod.symm⟩⟩
    obtain ⟨I,hull⟩ := finite_hull fin
    exact ⟨I,hull,within_hull hull sub ((hull_connected (h.bounds _ hz.1).1).inter
      (hull_connected (h.bounds _ hz.2.1).1))⟩
  choose! J intervals using hulls
  obtain ⟨fin,count⟩ := meeting_bounds h
  have clocks (z) (hz : z ∈ meetings G H) :
      Clock (G.clockAt z.1) ∧ Clock (G.clockAt z.2) :=
    ⟨motion_port (G.ready _ hz.1.1).valid _,motion_port (G.ready _ hz.2.1.1).valid _⟩
  have dis (z) (hz : z ∈ meetings G H) (y) (hy : y ∈ meetings G H)
      (eq : z.1.2 = y.1.2) (ne : z ≠ y) : Disjoint (J z) (J y) :=
    (meetings_disjoint h hz hy eq ne).mono (intervals z hz).2 (intervals y hy).2
  refine ⟨J,fin,count,?_,match_by_key Prod.snd (fun _ e => e.2.2.1) dis clocks,
    child_twins h (fun _ hz => (intervals _ hz).1.1)⟩
  intro z hz
  obtain ⟨u,v⟩ := intervals z hz
  exact ⟨u,v,hull_time (clocks z hz).1 (clocks z hz).2 u⟩

/-- The two roles are disjoint even when the time intervals are singletons. -/
theorem exclusive_use (keep : A.D ⊆ N.D) (marks : A.M ⊆ N.M)
    {J L : Entry × Entry → Set ℝ} {b c p q : Copy}
    (transfer : graphOf (links G) J (priorReading A) G.clockAt b c)
    (pairing : graphOf (meetings G H) L G.clockAt G.clockAt p q) : c ≠ p ∧ c ≠ q := by
  obtain ⟨left,right⟩ := no_reused_copy keep marks transfer.1 pairing.1
  exact ⟨fun e => left (congrArg (fun r : Copy => r.1.2) e),
    fun e => right (congrArg (fun r : Copy => r.1.2) e)⟩

end Lax610153Proofs
