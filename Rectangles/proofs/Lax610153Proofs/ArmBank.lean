import Lax610153.Transfer
import Lax610153Proofs.Assemble

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines
open Lax610153.Tiling Lax610153.Mixed Lax610153.Rotate Lax610153.Sectors
open Lax610153.Groups Lax610153.Patterns Lax610153.Atlas Lax610153.Orders
open Lax610153.Panels Lax610153.Banks Lax610153.Arms Lax610153.Fragments
open Lax610153.Ports Lax610153.PanelLemma Lax610153.Combs Lax610153.Transfer

/-- A supported arm is assigned to the port on its actual side of the spine. -/
theorem support_physical {B : Cell} {D M : Set Rod} {E : Set Stroke} {F : Finset Cell}
    {L : Cell → Labels} {U : Set (Set Cell)} {P : Set Cell → Set Rod} {C : Set Cell}
    {w : Stroke} {x : ℝ} (c : Plan B D M E F L) (til : PanelTiling B D M E F U P)
    (hw : w ∈ E) (iw : w.tip.rod ∉ M) (bx : AtBase M w.tip.rod x)
    (hc : C ∈ U) (hold : supported w.tip x (area C)) :
    ∃ i ∈ P C, i.label = w.tip.rod.label ∧
      w.tip.rod.bar.level ∈ interior (port C i) ∧ physical (C, i) = (i, w.tip.high) := by
  obtain ⟨i, hi, label, inPort, base⟩ := til.bases w hw iw x bx C hc hold
  obtain ⟨marked, _, banks, _⟩ := til.portData C hc i hi
  have dir := tooth_direction c.spines ⟨in_plan c hw, iw⟩ marked label.symm
  have level : x = i.bar.level := (along_cross base).resolve_left (fun par => dir par.1.symm)
  have hx := arm_base_inside c hw iw bx
  have tipArea : ray w.tip 0 ∈ area C := interior_subset (hold.1 (tip_in_arm _ hx))
  obtain ⟨R, rC, tipR⟩ := Set.mem_iUnion₂.mp tipArea
  have tcoord : coord (ray w.tip 0) i.bar.vertical = tipCoord w.tip := by
    cases hv : w.tip.rod.bar.vertical <;> cases iv : i.bar.vertical
    · exact (dir (hv.trans iv.symm)).elim
    · simp [coord, ray, along, position, tipCoord, hv]
    · simp [coord, ray, along, position, tipCoord, hv]
    · exact (dir (hv.trans iv.symm)).elim
  refine ⟨i, hi, label, inPort, ?_⟩
  cases high : w.tip.high
  · have tipBelow : coord (ray w.tip 0) i.bar.vertical < i.bar.level := by
      rw [tcoord, ← level]
      simpa [tipCoord, high] using hx.1
    have notPositive : ¬∀ Q ∈ C, positive i Q := by
      intro pos
      exact (not_lt_of_ge (pos R rC _ tipR)) tipBelow
    simp [physical, notPositive]
  · have tipAbove : i.bar.level < coord (ray w.tip 0) i.bar.vertical := by
      rw [tcoord, ← level]
      simpa [tipCoord, high] using hx.2
    have pos := banks.resolve_right fun neg => (not_lt_of_ge (neg R rC _ tipR)) tipAbove
    simpa [physical] using pos

end Lax610153Proofs
