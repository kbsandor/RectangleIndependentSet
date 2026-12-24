import Lax610153.Subdivision
import Lax610153Proofs.IndexedSum
import Lax610153Proofs.BaseHulls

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
open Lax610153.Subdivision

variable {B R : Cell} {A : Source B} {N : Layout B} {C K : Set Cell} {w u : Stroke} {x t : ℝ} {i j : Rod}
variable {s : Slot} {I : Set Slot} {Q : Set Cell} {m : Motion}

theorem source_entries (A : Source B) :
    (entries A.U A.P).Finite ∧ (entries A.U A.P).ncard ≤ 2 * A.U.ncard :=
  indexed_const A.finite A.P 2 A.portCount

private theorem open_port {V : Set (Set Cell)} {P : Set Cell → Set Rod}
    (data : ∀ C ∈ V, ∀ i ∈ P C, ∃ l r, l < r ∧ port C i = Set.Icc l r)
    (z : Entry) (h : z ∈ entries V P) :
    ∃ l r, l < r ∧ interior (port z.1 z.2) = Set.Ioo l r := by
  obtain ⟨l,r,lt,e⟩ := data _ h.1 _ h.2
  exact ⟨l,r,lt,by rw [e,interior_Icc]⟩

theorem source_overlay (A : Source B) (N : Layout B) : ∃ H, Overlay A N H := by
  let Z := overlaps A.U A.P N.U N.P
  have old := open_port (fun C h i hi => (A.portData C h i hi).2)
  have new := open_port (fun C h i hi => (N.til.portData C h i hi).2.1)
  obtain ⟨fa,ba⟩ := source_entries A
  obtain ⟨fn,bn⟩ := entries_bound N.til
  let int (z : Entry) := interior (port z.1 z.2)
  have size : Z.ncard ≤ 2 * A.U.ncard + 2 * N.U.ncard :=
    (keyed_overlay fa fn int int physical physical old new A.separate (entries_apart N.til)).trans
      (Nat.add_le_add ba bn)
  have pick (z) (hz : z ∈ Z) : ∃ I, Hull (sites A.M A.E z) I ∧ I ⊆ common z := by
    have fin : (sites A.M A.E z).Finite := by
      apply ((drawn_info A.plan.done.1).1.image (fun w => w.tip.rod.bar.level)).subset
      rintro t ⟨_,w,hw,_,e,_⟩
      exact ⟨w,hw,e⟩
    obtain ⟨I,h⟩ := finite_hull fin
    refine ⟨I,h,?_⟩
    rcases h.2 with rfl | ⟨l,hl,r,hr,_,rfl⟩
    · exact Set.empty_subset _
    have convex : (common z).OrdConnected := by
      obtain ⟨_,_,_,e⟩ := old _ hz.1
      obtain ⟨_,_,_,d⟩ := new _ hz.2.1
      rw [common,e,d]
      exact Set.ordConnected_Ioo.inter Set.ordConnected_Ioo
    exact convex.out hl.1 hr.1
  choose! H h using pick
  refine ⟨H,(fa.prod fn).subset (fun _ e => ⟨e.1,e.2.1⟩),size,h,?_,?_⟩
  · intro z hz y hy key ne
    by_cases eq : z.1 = y.1
    · have sides := hz.2.2.1.symm.trans (key.trans hy.2.2.1)
      exact (entries_apart N.til _ _ hz.2.1 hy.2.1 sides
        (fun e => ne (Prod.ext eq e))).mono
          ((h z hz).2.trans Set.inter_subset_right) ((h y hy).2.trans Set.inter_subset_right)
    exact (A.separate _ _ hz.1 hy.1 key eq).mono
      ((h z hz).2.trans Set.inter_subset_left) ((h y hy).2.trans Set.inter_subset_left)
  · intro z hz
    exact hull_time ((A.timed.schedule _ hz.1.1).clocks _ hz.1.2)
      ((N.timed.schedule _ hz.2.1.1).clocks _ hz.2.1.2) (h z hz).1

end Lax610153Proofs
