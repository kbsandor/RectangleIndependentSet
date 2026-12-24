import Lax610153.Subdivision
import Lax610153Proofs.PairingTheorem

namespace Lax610153Proofs
open Lax610153.Predecessor
open Lax610153.Definitions Lax610153.Extensions Lax610153.Regions
open Lax610153.Groups Lax610153.Sectors Lax610153.Arms Lax610153.Panels
open Lax610153.Fragments Lax610153.Ports Lax610153.Sweeps Lax610153.Transfer
open Lax610153.Subdivision

private theorem carried_panel_unique {B : Cell} (A : Layout B) {K Q : Set Cell}
    (hk : K ∈ A.U) (hq : Q ∈ A.U) {w : Stroke}
    (inK : w ∈ carried A.M A.E K) (inQ : w ∈ carried A.M A.E Q) : K = Q := by
  obtain ⟨hw, iw, x, bx, heldK⟩ := inK
  obtain ⟨_, _, y, byBase, heldQ⟩ := inQ
  have tipK := heldK.1 (tip_in_arm w.tip (arm_base_inside A.plan hw iw bx))
  have tipQ := heldQ.1 (tip_in_arm w.tip (arm_base_inside A.plan hw iw byBase))
  by_contra ne
  exact Set.disjoint_left.mp (A.til.tiling.disjoint hk hq ne) tipK tipQ

theorem miss_count {B : Cell} (A : Source B) (N : Layout B) :
    ∃ key : Stroke → Set Cell, {w | oldMiss A N w}.Finite ∧
      {w | oldMiss A N w}.ncard ≤ (missed A.M A.E A.U).ncard ∧
      ∀ K ∈ N.U, ∀ w ∈ carried N.M N.E K, oldMiss A N w → key w = K := by
  classical
  let bad : Set Stroke := {w | oldMiss A N w}
  let before := missed A.M A.E A.U
  have finiteBad : bad.Finite := (drawn_info N.plan.done.1).1.subset (fun _ h => h.1)
  have finiteBefore : before.Finite := (drawn_info A.plan.done.1).1.subset (fun _ h => h.1)
  let : Finite before := Set.finite_coe_iff.mpr finiteBefore
  let pick (w : bad) : before := ⟨w.property.2.choose, w.property.2.choose_spec.1⟩
  have tip (w : bad) : (pick w).val.tip = w.val.tip := w.property.2.choose_spec.2
  have inj : Function.Injective pick := by
    intro w z eq
    apply Subtype.ext
    apply (drawn_info N.plan.done.1).2.2 w.property.1 z.property.1
    exact (tip w).symm.trans ((congrArg (fun u : before => u.val.tip) eq).trans (tip z))
  have count : bad.ncard ≤ before.ncard := by
    simpa only [Nat.card_coe_set_eq] using Nat.card_le_card_of_injective pick inj
  let key (w : Stroke) : Set Cell :=
    if h : ∃ K ∈ N.U, w ∈ carried N.M N.E K then h.choose else ∅
  refine ⟨key, finiteBad, count, ?_⟩
  intro K hk w hw _
  have assigned : ∃ Q ∈ N.U, w ∈ carried N.M N.E Q := ⟨K, hk, hw⟩
  dsimp only [key]
  rw [dif_pos assigned]
  exact carried_panel_unique N assigned.choose_spec.1 hk assigned.choose_spec.2 hw

theorem past_site {B : Cell} {A : Source B} {N : Layout B} {C K : Set Cell} {i : Rod} {w : Stroke}
    (keep : A.D ⊆ N.D) (marks : A.M ⊆ N.M) (hc : C ∈ A.U) (hk : K ∈ N.U)
    (hi : i ∈ N.P K) (hw : w ∈ carried N.M N.E K) (lab : i.label = w.tip.rod.label)
    (old : past A C w) :
    ((C, i), (K, i)) ∈ overlaps A.U A.P N.U N.P ∧
      w.tip.rod.bar.level ∈ sites A.M A.E ((C, i), (K, i)) := by
  obtain ⟨u, ⟨hu, iu, x, bx, heldOld⟩, tip⟩ := old
  obtain ⟨hw, iw, y, byBase, heldNew⟩ := hw
  have rod : u.tip.rod = w.tip.rod := congrArg Tip.rod tip
  have bx' : AtBase N.M w.tip.rod x := by
    rw [← rod]
    obtain ⟨p, j, hj, same, meet⟩ := bx
    exact ⟨p, j, marks hj, same, meet⟩
  have inNew : w.tip.rod ∈ N.D := rod ▸ keep (in_plan A.plan hu)
  have xy := along_injective w.tip.rod.bar
    ((base_unique N.plan.diagram N.plan.spines ⟨inNew, iw⟩).unique bx' byBase)
  have heldNew' : supported w.tip x (area K) := xy.symm ▸ heldNew
  obtain ⟨j, hj, jlab, oldMid, oldKey⟩ := A.bases u hu iu x bx C hc heldOld
  obtain ⟨k, hK, klab, newMid, newKey⟩ := support_physical N.plan N.til hw iw bx' hk heldNew'
  have marked := (N.til.portData K hk i hi).1
  have ij : i = j := N.plan.spines.labels marked (marks (A.portData C hc j hj).1)
    (lab.trans ((congrArg Rod.label rod).symm.trans jlab.symm))
  have ik : i = k := N.plan.spines.labels marked (N.til.portData K hk k hK).1
    (lab.trans klab.symm)
  subst j
  subst k
  have level : u.tip.rod.bar.level = w.tip.rod.bar.level := congrArg (fun q => q.bar.level) rod
  have commonBase : w.tip.rod.bar.level ∈ common ((C, i), (K, i)) :=
    ⟨level ▸ oldMid, newMid⟩
  have key : physical (C, i) = physical (K, i) := by
    rw [oldKey, newKey, tip]
  refine ⟨⟨⟨hc, hj⟩, ⟨hk, hi⟩, key, ⟨_, commonBase⟩⟩,
    ⟨commonBase, u, hu, iu, level, jlab, oldKey, x, bx, heldOld, ?_⟩⟩
  rw [tip]
  exact heldNew'

end Lax610153Proofs
