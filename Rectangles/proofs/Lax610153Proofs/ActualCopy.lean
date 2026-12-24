import Lax610153.Copies
import Lax610153Proofs.TransferHulls

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines
open Lax610153.Tiling Lax610153.Mixed Lax610153.Rotate Lax610153.Sectors
open Lax610153.Groups Lax610153.Patterns Lax610153.Atlas Lax610153.Orders
open Lax610153.Panels Lax610153.Banks Lax610153.Arms Lax610153.Fragments
open Lax610153.Ports Lax610153.PanelLemma Lax610153.Combs
open Lax610153.Transfer Lax610153.Sweeps Lax610153.Schedules Lax610153.Copies

variable {B : Box ℝ} {D M D' M' : Set Rod} {E E' : Set Stroke}
variable {F F' : Finset Cell} {L L' : Cell → Labels}
variable {U V : Set (Set Cell)} {P P' : Set Cell → Set Rod} {C K : Set Cell}
variable {times times' : Set Cell → Stroke → ℝ} {read read' : Entry → ℝ → ℝ}
variable {cuts cuts' : Set Cell → ℝ → Region} {w : Stroke} {x : ℝ}

/-- The same supported arm is read at the same physical site in both drawings. -/
theorem actual_copy (c : Plan B D M E F L) (c' : Plan B D' M' E' F' L')
    (old : PanelTiling B D M E F U P) (newer : PanelTiling B D' M' E' F' V P')
    (timed : Timed M E U P times read cuts) (timed' : Timed M' E' V P' times' read' cuts')
    (keep : D ⊆ D') (marks : M ⊆ M') {H : Entry × Entry → Set ℝ}
    (incl : ∀ z ∈ overlaps U P V P', sites M E z ⊆ H z)
    (hw : w ∈ E) (iw : w.tip.rod ∉ M) (bx : AtBase M w.tip.rod x)
    (hc : C ∈ U) (hk : K ∈ V) (h : supported w.tip x (area C))
    (h' : supported w.tip x (area K)) :
    ∃ v ∈ E', v.tip = w.tip ∧ ∃ i ∈ P C, i ∈ P' K ∧ i.label = w.tip.rod.label ∧
      graphOf (overlaps U P V P') H read read' ((C, i), times C w) ((K, i), times' K v) := by
  obtain ⟨i, hi, label, inOld, side⟩ := support_physical c old hw iw bx hc h
  have im := (old.portData C hc i hi).1
  have im' := marks im
  have stillTooth : w.tip.rod ∉ M' := fun wm =>
    iw (c'.spines.labels im' wm label ▸ im)
  have retainedBase : AtBase M' w.tip.rod x := by
    obtain ⟨a, j, hj, same, b⟩ := bx
    exact ⟨a, j, marks hj, same, b⟩
  have nextTip : w.tip ∈ Stroke.tip '' E' := by
    rw [c'.done.2]
    exact keep (in_plan c hw)
  obtain ⟨v, hv, tip⟩ := nextTip
  have iv : v.tip.rod ∉ M' := by simpa only [tip] using stillTooth
  have bv : AtBase M' v.tip.rod x := by simpa only [tip] using retainedBase
  have heldV : supported v.tip x (area K) := by simpa only [tip] using h'
  obtain ⟨j, hj, labelV, inNew, sideV⟩ := support_physical c' newer hv iv bv hk heldV
  rw [tip] at labelV inNew sideV
  have same := c'.spines.labels im' (newer.portData K hk j hj).1 (label.trans labelV.symm)
  subst j
  let z : Entry × Entry := ((C, i), (K, i))
  have overlap : z ∈ overlaps U P V P' :=
    ⟨⟨hc, hi⟩, ⟨hk, hj⟩, side.trans sideV.symm, w.tip.rod.bar.level, inOld, inNew⟩
  have site : w.tip.rod.bar.level ∈ sites M E z :=
    ⟨⟨inOld, inNew⟩, w, hw, iw, rfl, label, side, x, bx, h, h'⟩
  have onOld : w ∈ carried M E C := ⟨hw, iw, x, bx, h⟩
  have onNew : v ∈ carried M' E' K := ⟨hv, iv, x, bv, heldV⟩
  have readOld := (timed.schedule C hc).reads w onOld i hi label
  have readNew := (timed'.schedule K hk).reads v onNew i hj (by simpa only [tip] using label)
  rw [tip] at readNew
  exact ⟨v, hv, tip, i, hi, hj, label, overlap, w.tip.rod.bar.level, incl z overlap site, readOld, readNew⟩

end Lax610153Proofs
