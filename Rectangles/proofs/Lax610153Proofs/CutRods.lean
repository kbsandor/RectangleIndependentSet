import Lax610153.Schedules
import Lax610153Proofs.PanelTheorem

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines Lax610153.Regions
open Lax610153.Extensions Lax610153.Lines Lax610153.Rotate Lax610153.Mixed
open Lax610153.Atlas Lax610153.Groups Lax610153.Panels Lax610153.Arms
open Lax610153.Fragments Lax610153.PanelLemma Lax610153.Sweeps Lax610153.Schedules

variable {B : Cell} {D M : Set Rod} {E : Set Stroke} {F : Finset Cell}
variable {L : Cell → Labels} {C : Set Cell}

/-- A scheduled cut can meet one supported arm at its event and at most two
protruding arms. Their original rods cover all rod points on the cut. -/
theorem cut_rods {U : Set (Set Cell)} {P : Set Cell → Set Rod} {time : Stroke → ℝ}
    {read : Rod → ℝ → ℝ} {cuts : ℝ → Region} (c : Plan B D M E F L)
    (til : PanelTiling B D M E F U P) (hc : C ∈ U)
    (sch : Schedule M E C (P C) time read cuts) (t : ℝ) :
    ∃ K : Set Rod, K.Finite ∧ K ⊆ D ∧ K.ncard ≤ 3 ∧ drawing D ∩ cuts t ⊆ drawing K := by
  classical
  let A : Set Stroke := {w ∈ carried M E C | time w = t}
  let X := protrusions M E C
  let rodOf (w : Stroke) := w.tip.rod
  let K := rodOf '' (A ∪ X)
  have finiteE := (drawn_info c.done.1).1
  have finiteA : A.Finite := finiteE.subset fun _ hw => hw.1.1
  have finiteX : X.Finite := finiteE.subset fun _ hw => hw.1
  have countA : A.ncard ≤ 1 := (Set.ncard_le_one finiteA).mpr fun _ hw _ hv =>
    sch.distinct hw.1 hv.1 (hw.2.trans hv.2.symm)
  have countX : X.ncard ≤ 2 := til.extra C hc
  refine ⟨K, (finiteA.union finiteX).image _, ?_, ?_, ?_⟩
  · rintro i ⟨w, hw, rfl⟩
    exact in_plan c (hw.elim (fun h => h.1.1) (fun h => h.1))
  · have imageBound := Set.ncard_image_le (f := rodOf) (finiteA.union finiteX)
    have unionBound := Set.ncard_union_le A X
    change (rodOf '' (A ∪ X)).ncard ≤ 3
    omega
  · intro p hp
    obtain ⟨i, hi, point⟩ := Set.mem_iUnion₂.mp hp.1
    have inside := sch.interior t hp.2
    have avoids : p ∉ drawing M := fun hm =>
      Set.disjoint_left.mp (til.clear C hc) inside hm
    have nonspine : i ∉ M := fun hm => avoids (Set.mem_iUnion₂.mpr ⟨i, hm, point⟩)
    obtain ⟨x, _, base⟩ := tooth_base_coord c.diagram c.spines ⟨hi, nonspine⟩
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
    have hit : e ∈ Stroke.tip '' E := by
      rw [c.done.2]
      exact hi
    obtain ⟨w, hw, eqTip⟩ := hit
    have sameRod : w.tip.rod = i := congrArg Tip.rod eqTip
    have iw : w.tip.rod ∉ M := sameRod.symm ▸ nonspine
    have bw : AtBase M w.tip.rod x := sameRod.symm ▸ base
    have armPoint : p ∈ arm w.tip x := by
      rw [eqTip]
      exact ⟨s, step, eq⟩
    have relevant : w ∈ A ∪ X := by
      by_cases held : supported w.tip x (area C)
      · have atTime : t = time w := by
          by_contra ne
          have both : p ∈ arm w.tip x ∩ cuts t := ⟨armPoint, hp.2⟩
          rw [sch.at_event w hw iw x bw held t, if_neg ne] at both
          exact both
        exact Or.inl ⟨⟨hw, iw, x, bw, held⟩, atTime.symm⟩
      · exact Or.inr ⟨hw, iw, x, bw, ⟨p, armPoint, inside⟩, held⟩
    exact Set.mem_iUnion₂.mpr ⟨i, ⟨w, relevant, sameRod⟩, point⟩

end Lax610153Proofs
