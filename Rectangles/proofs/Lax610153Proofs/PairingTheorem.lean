import Lax610153Proofs.TwinHulls
import Lax610153Proofs.TwinCopy
import Lax610153Proofs.OppositeCount
import Lax610153Proofs.CopyTheorem

/-!
# Pairings on new spines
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
open Lax610153.Transport
variable {D' M' : Set Rod} {E' : Set Stroke} {F' : Finset Cell} {L' : Cell → Labels}
variable {V : Set (Set Cell)} {P' : Set Cell → Set Rod} {K : Set Cell}
variable {times times' : Set Cell → Stroke → ℝ} {read read' : Entry → ℝ → ℝ}
variable {cuts cuts' : Set Cell → ℝ → Region}
variable {ι : Type} {S : ι → Segment} {q q' : State ι} {d₀ d₁ : ℕ}

open Lax610153.Pairings

theorem new_spine_pairs (N : Set Rod) (c : Plan B D M E F L)
    (til : PanelTiling B D M E F U P) (timed : Timed M E U P times read cuts) :
    ∃ H, NewPairs N M E U P times read H := by
  obtain ⟨H,hull,dis⟩ := twin_hulls N c til
  obtain ⟨fin,count⟩ := opposite_count N til
  have clocks (z) (hz : z ∈ opposite N U P) : Clock (read z.1) ∧ Clock (read z.2) :=
    ⟨(timed.schedule _ hz.1.1).clocks _ hz.1.2,(timed.schedule _ hz.2.1.1).clocks _ hz.2.1.2⟩
  refine ⟨H,fin,count,hull,?_,match_by_key Prod.snd (fun _ h => h.2.2.1) dis clocks,
    twin_copy c til timed (fun _ hz => (hull _ hz).1.1)⟩
  intro z hz
  exact hull_time (clocks z hz).1 (clocks z hz).2 (hull z hz).1

theorem fresh_pair_avoids_copies (old : PanelTiling B D M E F U P)
    {z y : Entry × Entry} (transfer : z ∈ overlaps U P V P') (pairing : y ∈ opposite M V P') :
    z.2.2 ≠ y.1.2 ∧ z.2.2 ≠ y.2.2 := by
  have marked := (old.portData _ transfer.1.1 _ transfer.1.2).1
  have prev : z.1.2 = z.2.2 := congrArg Prod.fst transfer.2.2.1
  have diff : z.2.2 ≠ y.1.2 :=
    fun eq => pairing.2.2.2.1 ((prev.trans eq) ▸ marked)
  exact ⟨diff, by rw [← pairing.2.2.1]; exact diff⟩

/-- Simultaneous bounds for the provisional construction, before any
subdivision used to reconcile transfers from different sources. -/
theorem provisional_update [DecidableEq ι] (g : Rules ι) (hd : 0 < d₁)
    (h : Recorded S B q D) (ne : M.Nonempty)
    (prior : Stage S d₀ q B D M E F L U P times read cuts) :
    ∃ q' D' M' E' F' L' V P' times' read' cuts' H J,
      Relation.ReflTransGen (Step S B g d₁) q q' ∧ D ⊆ D' ∧ M ⊆ M' ∧
      Recorded S B q' D' ∧ Stopped S B g d₁ q' ∧
      Rod.bar '' (D' \ M') = Rod.bar '' (D \ M) ∪ S '' ((q.free : Set ι) \ (q'.free : Set ι)) ∧
      Stage S d₁ q' B D' M' E' F' L' V P' times' read' cuts' ∧
      CopyTransfer M E E' U V P P' times times' read read' H ∧
      NewPairs M M' E' V P' times' read' J ∧
      (overlaps U P V P').ncard + (opposite M V P').ncard + V.ncard +
        (missed M' E' V).ncard ≤ 2 * U.ncard + 344 * M'.ncard := by
  obtain ⟨q',D',M',E',F',L',V,P',times',read',cuts',H,path,keep,marks,h',stop,teeth,stage,transfer⟩ :=
    restart_with_copies g hd h ne prior
  obtain ⟨J,pairs⟩ := new_spine_pairs M stage.plan stage.panels stage.timed
  refine ⟨q',D',M',E',F',L',V,P',times',read',cuts',H,J,
    path,keep,marks,h',stop,teeth,stage,transfer,pairs,?_⟩
  have := stage.panels.count
  have := stage.panels.losses
  have := transfer.count
  have := pairs.count
  omega

end Lax610153Proofs
