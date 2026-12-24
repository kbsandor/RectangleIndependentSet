import Lax610153.Pairings
import Lax610153Proofs.ActualCopy

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Extensions Lax610153.Mixed Lax610153.Groups
open Lax610153.Atlas Lax610153.Panels Lax610153.Arms Lax610153.PanelLemma
open Lax610153.Transfer Lax610153.Sweeps Lax610153.Schedules Lax610153.Copies
open Lax610153.Pairings Lax610153.Rotate

variable {B : Cell} {D M : Set Rod} {E : Set Stroke} {F : Finset Cell} {L : Cell → Labels}
variable {U : Set (Set Cell)} {P : Set Cell → Set Rod}
variable {times : Set Cell → Stroke → ℝ} {read : Entry → ℝ → ℝ} {cuts : Set Cell → ℝ → Region}

/-- The two supported arms of an actual tooth are paired by their common base coordinate. -/
theorem twin_copy {N : Set Rod} {H : Entry × Entry → Set ℝ}
    (c : Plan B D M E F L) (til : PanelTiling B D M E F U P)
    (timed : Timed M E U P times read cuts)
    (incl : ∀ z ∈ opposite N U P, doubleSites M E z ⊆ H z) :
    ∀ C ∈ U, ∀ K ∈ U, ∀ w u, twins M E C K w u → ∀ i ∈ M, i ∉ N →
      i.label = w.tip.rod.label → i ∈ P C ∧ i ∈ P K ∧
        graphOf (opposite N U P) H read read ((C, i), times C w) ((K, i), times K u) := by
  intro C hc K hk w u pair i im notOld label
  have data := pair
  obtain ⟨hw, hu, rod, iw, high, low, x, bx, heldC, heldK⟩ := data
  have iu : u.tip.rod ∉ M := rod ▸ iw
  have bu : AtBase M u.tip.rod x := rod ▸ bx
  have labelU : i.label = u.tip.rod.label := label.trans (congrArg Rod.label rod)
  obtain ⟨j, hj, labJ, inC, sideC⟩ := support_physical c til hw iw bx hc heldC
  have ij := c.spines.labels im (til.portData C hc j hj).1 (label.trans labJ.symm)
  subst j
  obtain ⟨k, hki, labK, inK, sideK⟩ := support_physical c til hu iu bu hk heldK
  have ik := c.spines.labels im (til.portData K hk k hki).1 (labelU.trans labK.symm)
  subst k
  have lev := congrArg (fun r : Rod => r.bar.level) rod
  let z : Entry × Entry := ((C, i), (K, i))
  have base : w.tip.rod.bar.level ∈ common z := ⟨inC, lev.symm ▸ inK⟩
  have positive := (congrArg (fun p : Rod × Bool => p.2) sideC).trans high
  have negative := (congrArg (fun p : Rod × Bool => p.2) sideK).trans low
  have oppositeEntry : z ∈ opposite N U P :=
    ⟨⟨hc, hj⟩, ⟨hk, hki⟩, rfl, notOld, positive, negative, w.tip.rod.bar.level, base⟩
  have site : w.tip.rod.bar.level ∈ doubleSites M E z := ⟨base, w, u, pair, rfl, label⟩
  have cArm : w ∈ carried M E C := ⟨hw, iw, x, bx, heldC⟩
  have kArm : u ∈ carried M E K := ⟨hu, iu, x, bu, heldK⟩
  have readC := (timed.schedule C hc).reads w cArm i hj label
  have readK := (timed.schedule K hk).reads u kArm i hki labelU
  exact ⟨hj, hki, oppositeEntry, w.tip.rod.bar.level, incl z oppositeEntry site, readC,
    lev.symm ▸ readK⟩

end Lax610153Proofs
