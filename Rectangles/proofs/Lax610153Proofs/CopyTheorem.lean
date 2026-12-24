import Lax610153.Transport
import Lax610153Proofs.ActualCopy
import Lax610153Proofs.CopyMatching
import Lax610153Proofs.HullTime
import Lax610153Proofs.SweepTheorem

/-!
# Copies at consecutive thresholds
This is injectivity and coverage of the transfer on copies.
The final statement isolates a sufficient criterion for coherence
of the two copies of a position.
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

theorem copy_transfer (c : Plan B D M E F L) (c' : Plan B D' M' E' F' L')
    (old : PanelTiling B D M E F U P) (newer : PanelTiling B D' M' E' F' V P')
    (a : Timed M E U P times read cuts) (b : Timed M' E' V P' times' read' cuts')
    (keep : D ⊆ D') (marks : M ⊆ M') :
    ∃ H, CopyTransfer M E E' U V P P' times times' read read' H := by
  obtain ⟨fin,count,H,hulls,dis⟩ := continuing_hulls c old newer
  have clocks (z) (hz : z ∈ overlaps U P V P') :
      Clock (read z.1) ∧ Clock (read' z.2) :=
    ⟨(a.schedule _ hz.1.1).clocks _ hz.1.2,(b.schedule _ hz.2.1.1).clocks _ hz.2.1.2⟩
  refine ⟨H,fin,count,hulls,dis,?_,copy_matching (fun _ h => h.2.2.1) dis clocks,?_⟩
  · intro z hz
    exact hull_time (clocks z hz).1 (clocks z hz).2 (hulls z hz).1
  · intro w hw iw x bx C hc K hk h h'
    exact actual_copy c c' old newer a b keep marks (fun _ hz => (hulls _ hz).1.1)
      hw iw bx hc hk h h'

theorem restart_with_copies [DecidableEq ι] (g : Rules ι) (hd : 0 < d₁)
    (h : Recorded S B q D) (ne : M.Nonempty)
    (prior : Stage S d₀ q B D M E F L U P times read cuts) :
    ∃ q' D' M' E' F' L' V P' times' read' cuts' H,
      Relation.ReflTransGen (Step S B g d₁) q q' ∧ D ⊆ D' ∧ M ⊆ M' ∧
      Recorded S B q' D' ∧ Stopped S B g d₁ q' ∧
      Rod.bar '' (D' \ M') = Rod.bar '' (D \ M) ∪ S '' ((q.free : Set ι) \ (q'.free : Set ι)) ∧
      Stage S d₁ q' B D' M' E' F' L' V P' times' read' cuts' ∧
      CopyTransfer M E E' U V P P' times times' read read' H := by
  obtain ⟨q',D',M',path,keep,marks,h',stop,m',teeth⟩ :=
    assigned_threshold g hd h prior.plan.spines
  obtain ⟨E',F',L',V,P',times',read',cuts',stage⟩ :=
    stage_exists prior.plan.size hd h' m' (ne.mono marks) stop
  obtain ⟨H,transfer⟩ := copy_transfer prior.plan stage.plan prior.panels stage.panels
    prior.timed stage.timed keep marks
  exact ⟨q',D',M',E',F',L',V,P',times',read',cuts',H,path,keep,marks,h',stop,teeth,stage,transfer⟩

theorem coherent_if_shared {Z : Set (Entry × Entry)} {H : Entry × Entry → Set ℝ}
    (matched : PartialMatching (graphOf Z H read read'))
    (source : ∀ z ∈ Live Z H, ∀ w ∈ Live Z H, z.2.1 = w.2.1 → z.1.1 = w.1.1)
    (same : ∀ z ∈ Live Z H, ∀ w ∈ Live Z H, z.2.1 = w.2.1 → z.2 ≠ w.2 →
      (∀ t ∈ H z, read z.1 t = read' z.2 t)) : Coherent (graphOf Z H read read') := by
  have eq : graphOf Z H read read' = graphOf (Live Z H) H read read' := by
    funext x y
    apply propext
    exact ⟨fun h => ⟨⟨h.1,h.2.imp fun _ b => b.1⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  rw [eq] at matched ⊢
  exact common_time source same matched

end Lax610153Proofs
