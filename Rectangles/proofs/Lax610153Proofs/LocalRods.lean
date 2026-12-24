import Lax610153.Subdivision
import Lax610153Proofs.PairingTheorem

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Spines Lax610153.Extensions
open Lax610153.Groups Lax610153.Panels Lax610153.Arms Lax610153.Fragments
open Lax610153.Sweeps Lax610153.Subdivision

/-- An interior set meeting at most one supported arm meets the drawing
only on that arm's rod and the rods of the at most two protruding arms. -/
theorem local_rods {B : Cell} {N : Layout B} {K : Set Cell} (hk : K ∈ N.U)
    {P : Region} (sub : P ⊆ interior (area K))
    (one : ∀ w ∈ carried N.M N.E K, ∀ x, AtBase N.M w.tip.rod x →
      (arm w.tip x ∩ P).Nonempty → ∀ v ∈ carried N.M N.E K, ∀ y, AtBase N.M v.tip.rod y →
      (arm v.tip y ∩ P).Nonempty → w = v) :
    ∃ R : Set Rod, R.Finite ∧ R ⊆ N.D ∧ R.ncard ≤ 3 ∧ drawing N.D ∩ P ⊆ drawing R := by
  classical
  let A : Set Stroke := {w ∈ carried N.M N.E K | ∃ x, AtBase N.M w.tip.rod x ∧
    (arm w.tip x ∩ P).Nonempty}
  let X := protrusions N.M N.E K
  let rodOf (w : Stroke) := w.tip.rod
  let R := rodOf '' (A ∪ X)
  have finiteE := (drawn_info N.plan.done.1).1
  have finiteA : A.Finite := finiteE.subset fun _ hw => hw.1.1
  have finiteX : X.Finite := finiteE.subset fun _ hw => hw.1
  have countA : A.ncard ≤ 1 := by
    apply (Set.ncard_le_one finiteA).mpr
    rintro w ⟨wHeld, x, wBase, wMeets⟩ v ⟨vHeld, y, vBase, vMeets⟩
    exact one w wHeld x wBase wMeets v vHeld y vBase vMeets
  have countX : X.ncard ≤ 2 := N.til.extra K hk
  refine ⟨R, (finiteA.union finiteX).image _, ?_, ?_, ?_⟩
  · rintro i ⟨w, hA | hX, rfl⟩
    · exact in_plan N.plan hA.1.1
    · exact in_plan N.plan hX.1
  · have imageBound := Set.ncard_image_le (f := rodOf) (finiteA.union finiteX)
    have unionBound := Set.ncard_union_le A X
    change (rodOf '' (A ∪ X)).ncard ≤ 3
    omega
  · intro p hp
    obtain ⟨i, hi, point⟩ := Set.mem_iUnion₂.mp hp.1
    have inside := sub hp.2
    have avoids : p ∉ drawing N.M := fun hm => Set.disjoint_left.mp (N.til.clear K hk) inside hm
    have nonspine : i ∉ N.M := fun hm => avoids (Set.mem_iUnion₂.mpr ⟨i, hm, point⟩)
    obtain ⟨x, _, base⟩ := tooth_base_coord N.plan.diagram N.plan.spines ⟨hi, nonspine⟩
    obtain ⟨s, hs, eq⟩ := on_rod point
    have away : s ≠ x := by
      intro same
      obtain ⟨j, hj, _, hBase⟩ := base.2
      have h : along i.bar x = p := same ▸ eq
      exact avoids (Set.mem_iUnion₂.mpr ⟨j, hj, h ▸ hBase⟩)
    let e : Tip := ⟨i, decide (x < s)⟩
    have step : s ∈ PathTo x (tipCoord e) e.high := by
      by_cases right : x < s
      · simp [e, PathTo, tipCoord, right, hs.2]
      · have left : s < x := lt_of_le_of_ne (le_of_not_gt right) away
        simp [e, PathTo, tipCoord, right, left, hs.1]
    have hit : e ∈ Stroke.tip '' N.E := by
      rw [N.plan.done.2]
      exact hi
    obtain ⟨w, hw, eqTip⟩ := hit
    have sameRod : w.tip.rod = i := congrArg Tip.rod eqTip
    have iw : w.tip.rod ∉ N.M := sameRod.symm ▸ nonspine
    have bw : AtBase N.M w.tip.rod x := sameRod.symm ▸ base
    have armPoint : p ∈ arm w.tip x := by
      rw [eqTip]
      exact ⟨s, step, eq⟩
    have relevant : w ∈ A ∪ X := by
      by_cases held : supported w.tip x (area K)
      · exact Or.inl ⟨⟨hw, iw, x, bw, held⟩, x, bw, p, armPoint, hp.2⟩
      · exact Or.inr ⟨hw, iw, x, bw, ⟨p, armPoint, inside⟩, held⟩
    exact Set.mem_iUnion₂.mpr ⟨i, ⟨w, relevant, sameRod⟩, point⟩

end Lax610153Proofs
