import Lax610153Proofs.PairingTheorem

/-!
# Preserving an arm's support under restriction to a box
-/

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines Lax610153.Regions
open Lax610153.Extensions Lax610153.Sectors Lax610153.Groups Lax610153.Arms

private theorem at_base_in_closure {e : Tip} {x : ℝ}
    (h : x ∈ Set.Ioo e.rod.bar.lo e.rod.bar.hi) :
    along e.rod.bar x ∈ closure (arm e x) := by
  have cont : Continuous (along e.rod.bar) := by
    change Continuous fun t => along e.rod.bar t
    cases v : e.rod.bar.vertical
    · simp only [along, v, Bool.false_eq_true, if_false]
      exact continuous_id.prodMk continuous_const
    · simp only [along, v, if_true]
      exact continuous_const.prodMk continuous_id
  have close : x ∈ closure (PathTo x (tipCoord e) e.high) := by
    cases v : e.high
    · simp only [PathTo, tipCoord, v, Bool.false_eq_true, if_false, closure_Ico h.1.ne]
      exact ⟨h.1.le, le_rfl⟩
    · simp only [PathTo, tipCoord, v, if_true, closure_Ioc h.2.ne]
      exact ⟨le_rfl, h.2.le⟩
  exact image_closure_subset_closure_image cont (Set.mem_image_of_mem _ close)

private theorem across_box {R : Cell} {s : Segment} {x y : ℝ}
    (base : along s x ∈ boxSet R) (armPoint : along s y ∈ interior (boxSet R)) (a : Bool) :
    Branch (boxSet R) (along s x) (!s.vertical) a := by
  rw [boxSet, interior_prod_eq, interior_Icc, interior_Icc] at armPoint
  cases v : s.vertical
  · simp only [along, v, Bool.false_eq_true, if_false] at base armPoint
    let side : Segment := ⟨true, R.y.lo, R.y.hi, x, armPoint.2.1.trans armPoint.2.2⟩
    have sideInside : points side ⊆ boxSet R := by
      rintro ⟨u, t⟩ ⟨rfl, ht⟩
      exact ⟨base.1, ht⟩
    have branch := branch_from_bar (s := side) armPoint.2 sideInside a
    simpa only [side, along, v, Bool.false_eq_true, if_false, if_true, Bool.not_false] using branch
  · simp only [along, v, if_true] at base armPoint
    let side : Segment := ⟨false, R.x.lo, R.x.hi, x, armPoint.1.1.trans armPoint.1.2⟩
    have sideInside : points side ⊆ boxSet R := by
      rintro ⟨t, u⟩ ⟨ht, rfl⟩
      exact ⟨ht, base.2⟩
    have branch := branch_from_bar (s := side) armPoint.1 sideInside a
    simpa only [side, along, v, Bool.false_eq_true, if_false, if_true, Bool.not_true] using branch

theorem box_support {R : Cell} {P : Region} {e : Tip} {x : ℝ} (sub : boxSet R ⊆ P)
    (inside : x ∈ Set.Ioo e.rod.bar.lo e.rod.bar.hi) (held : supported e x P)
    (part : arm e x ⊆ interior (boxSet R)) : supported e x (boxSet R) := by
  have closed : IsClosed (boxSet R) := isClosed_Icc.prod isClosed_Icc
  have base := closure_minimal (part.trans interior_subset) closed (at_base_in_closure inside)
  have tip : tipCoord e ∈ PathTo x (tipCoord e) e.high := by
    cases v : e.high <;> simp only [PathTo, tipCoord, v, Bool.false_eq_true, if_false, if_true]
    · exact ⟨le_rfl, inside.1⟩
    · exact ⟨inside.2, le_rfl⟩
  have armPoint := part (Set.mem_image_of_mem _ tip)
  refine ⟨part, fun a => ?_⟩
  obtain ⟨t, tpos, boxBranch⟩ := across_box base armPoint a
  obtain ⟨u, upos, outerBranch⟩ := held.2 a
  refine ⟨min t u, lt_min tpos upos, fun s hs => ?_⟩
  exact ⟨subset_closure (boxBranch s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩),
    fun h => (outerBranch s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩).2 (interior_mono sub h)⟩

theorem support_between {P Q R : Region} {e : Tip} {x : ℝ} (le : P ⊆ Q) (ge : Q ⊆ R)
    (h : supported e x P) (k : supported e x R) (cl : IsClosed P) : supported e x Q := by
  refine ⟨h.1.trans (interior_mono le), fun a => ?_⟩
  obtain ⟨t, tpos, innerBranch⟩ := h.2 a
  obtain ⟨u, upos, outerBranch⟩ := k.2 a
  refine ⟨min t u, lt_min tpos upos, fun s hs => ?_⟩
  have withinP := (innerBranch s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩).1
  rw [cl.closure_eq] at withinP
  exact ⟨subset_closure (le withinP),
    fun h => (outerBranch s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩).2 (interior_mono ge h)⟩

end Lax610153Proofs
