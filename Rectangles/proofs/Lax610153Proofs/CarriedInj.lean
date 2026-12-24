import Lax610153.Sweeps
import Lax610153Proofs.PanelTheorem
import Lax610153Proofs.ArmBank

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines Lax610153.Tiling
open Lax610153.Mixed Lax610153.Rotate Lax610153.Sectors Lax610153.Groups Lax610153.Patterns
open Lax610153.Atlas Lax610153.Orders Lax610153.Panels Lax610153.Banks Lax610153.Arms
open Lax610153.Fragments Lax610153.Ports Lax610153.PanelLemma Lax610153.Transfer Lax610153.Sweeps

variable {B : Cell} {D M : Set Rod} {E : Set Stroke} {F : Finset Cell} {L : Cell → Labels}
variable {C : Set Cell}

/-- One panel carries at most one arm of a given direction at each base coordinate. -/
theorem carried_injective (c : Plan B D M E F L) (ne : M.Nonempty)
    (hc : C ∈ chains (good B M E L F) (Join L)) {w u : Stroke}
    (hw : w ∈ carried M E C) (hu : u ∈ carried M E C) (same : sideOf w = sideOf u)
    (eq : w.tip.rod.bar.level = u.tip.rod.bar.level) : w = u := by
  obtain ⟨hw, iw, x, bx, ax⟩ := hw
  obtain ⟨hu, iu, y, by', ay⟩ := hu
  have dir : w.tip.rod.bar.vertical = u.tip.rod.bar.vertical := same
  have rod : w.tip.rod = u.tip.rod := by
    by_contra diff
    apply no_parallel (c.diagram.generic _ (in_plan c hw) _ (in_plan c hu) diff) dir 0 0
    cases hv : w.tip.rod.bar.vertical <;> simp [along, hv, ← dir, eq]
  obtain ⟨P, til⟩ := assemble_panels c ne
  have hC : C ∈ blocks F L (good B M E L F) := Or.inl hc
  obtain ⟨i, hi, ilab, _, hwi⟩ := support_physical c til hw iw bx hC ax
  obtain ⟨j, hj, jlab, _, huj⟩ := support_physical c til hu iu by' hC ay
  have sameLabel : i.label = j.label :=
    ilab.trans ((congrArg Rod.label rod).trans jlab.symm)
  have portsEq := c.spines.labels (til.portData C hC i hi).1 (til.portData C hC j hj).1 sameLabel
  subst j
  have sameEnd := congrArg Prod.snd (hwi.symm.trans huj)
  exact (drawn_info c.done.1).2.2 hw hu (congrArg₂ Tip.mk rod sameEnd)

end Lax610153Proofs
