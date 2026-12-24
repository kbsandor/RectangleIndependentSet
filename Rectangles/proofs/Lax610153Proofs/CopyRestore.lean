import Lax610153Proofs.AxisRegions
import Lax610153.Spines

/-!
# Restoring selected parallel copies by a change of coordinates
-/

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking
open Lax610153.Spines Lax610153.Schedules

/-- One endpoint coordinate. The true axis is the vertical coordinate. -/
def copyEndpoint (axis high : Bool) (s : Segment) : ℝ :=
  if s.vertical = axis then (if high then s.hi else s.lo) else s.level

theorem mem_heights_iff_copyEndpoint (axis : Bool) (s : Segment) (x : ℝ) :
    x ∈ heights (if axis then s else turn s) ↔ ∃ high : Bool, copyEndpoint axis high s = x := by
  cases axis <;> cases hv : s.vertical <;>
    simp [turn, heights, copyEndpoint, hv, Bool.exists_bool, eq_comm]

theorem copyEndpoint_mem_heights (axis high : Bool) (s : Segment) :
    copyEndpoint axis high s ∈ heights (if axis then s else turn s) :=
  (mem_heights_iff_copyEndpoint _ _ _).mpr ⟨high, rfl⟩

private theorem copyEndpoint_mem_frame {B : Box ℝ} {s : Segment}
    (inside : points s ⊆ openBox B) (axis high : Bool) :
    copyEndpoint axis high s ∈ (if axis then Set.Ioo B.y.lo B.y.hi else Set.Ioo B.x.lo B.x.hi) := by
  have p : (copyEndpoint false high s, copyEndpoint true high s) ∈ points s := by
    cases high <;> cases hv : s.vertical <;>
      simp [points, trace, copyEndpoint, hv, s.length_pos.le]
  have inner := inside p
  cases axis
  · exact inner.1
  · exact inner.2

private theorem restore_axis_samples {ι : Type} (F : Finset ι)
    (u v : ι → ℝ) {l r : ℝ} (lr : l < r)
    (uInside : ∀ i ∈ F, u i ∈ Set.Ioo l r) (vInside : ∀ i ∈ F, v i ∈ Set.Ioo l r)
    (same : ∀ i ∈ F, ∀ j ∈ F, v i = v j → u i = u j)
    (preserve : ∀ i ∈ F, ∀ j ∈ F, v i < v j → u i < u j) :
    ∃ g : ℝ ≃o ℝ, piecewise g ∧ (∀ x ∉ Set.Ioo l r, g x = x) ∧ ∀ i ∈ F, g (u i) = v i := by
  classical
  let X := insert l (insert r (F.image u))
  let f (x : ℝ) := if e : ∃ i ∈ F, u i = x then v e.choose else x
  have outcome (i : ι) (hi : i ∈ F) : f (u i) = v i := by
    have e : ∃ j ∈ F, u j = u i := ⟨i, hi, rfl⟩
    rw [show f (u i) = v e.choose from dif_pos e]
    rcases lt_trichotomy (v e.choose) (v i) with h | h | h
    · exact ((preserve _ e.choose_spec.1 i hi h).ne e.choose_spec.2).elim
    · exact h
    · exact ((preserve i hi _ e.choose_spec.1 h).ne e.choose_spec.2.symm).elim
  have left : f l = l := by
    change (if e : ∃ i ∈ F, u i = l then v e.choose else l) = l
    exact dif_neg (fun ⟨i, hi, eq⟩ => (uInside i hi).1.ne eq.symm)
  have right : f r = r := by
    change (if e : ∃ i ∈ F, u i = r then v e.choose else r) = r
    exact dif_neg (fun ⟨i, hi, eq⟩ => (uInside i hi).2.ne eq)
  have sample (x : ℝ) (hx : x ∈ X) :
      x = l ∨ x = r ∨ ∃ i ∈ F, u i = x := by
    rcases Finset.mem_insert.mp hx with h | h
    · exact Or.inl h
    rcases Finset.mem_insert.mp h with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Finset.mem_image.mp h))
  have ordered : StrictMonoOn f (X : Set ℝ) := by
    intro x hx y hy xy
    rcases sample x hx with rfl | rfl | ⟨i, hi, rfl⟩ <;>
      rcases sample y hy with rfl | rfl | ⟨j, hj, rfl⟩
    · exact (lt_irrefl _ xy).elim
    · simpa only [left, right] using lr
    · simpa only [left, outcome j hj] using (vInside j hj).1
    · exact (lr.not_gt xy).elim
    · exact (lt_irrefl _ xy).elim
    · exact ((uInside j hj).2.not_gt xy).elim
    · exact ((uInside i hi).1.not_gt xy).elim
    · simpa only [right, outcome i hi] using (vInside i hi).2
    · rw [outcome i hi, outcome j hj]
      rcases lt_trichotomy (v i) (v j) with eq | eq | eq
      · exact eq
      · exact (xy.ne (same i hi j hj eq)).elim
      · exact (xy.not_gt (preserve j hj i hi eq)).elim
  have allInside (x : ℝ) (hx : x ∈ X) : x ∈ Set.Icc l r := by
    rcases sample x hx with rfl | rfl | ⟨i, hi, rfl⟩
    · exact ⟨le_rfl, lr.le⟩
    · exact ⟨lr.le, le_rfl⟩
    · exact Set.Ioo_subset_Icc_self (uInside i hi)
  obtain ⟨g, fit, affine, a, b, early, late⟩ := finite_axis_interpolation X f ordered
  have atLeft : g l = l := (fit l (Finset.mem_insert_self _ _)).trans left
  have atRight : g r = r := (fit r (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).trans right
  have azero : a = 0 := by
    have bound := early l (fun x hx => (allInside x hx).1)
    linarith
  have bzero : b = 0 := by
    have bound := late r (fun x hx => (allInside x hx).2)
    linarith
  refine ⟨g, affine_pieces g.continuous affine, ?_, ?_⟩
  · intro x hx
    rcases le_or_gt x l with lower | lower
    · rw [early x (fun y hy => lower.trans (allInside y hy).1), azero, add_zero]
    · have upper : r ≤ x := le_of_not_gt fun h => hx ⟨lower, h⟩
      rw [late x (fun y hy => (allInside y hy).2.trans upper), bzero, add_zero]
  · intro i hi
    exact (fit (u i) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ hi)))).trans (outcome i hi)

/-- Matching both endpoint coordinates, with the same orientation, sends
the entire closed segment exactly to its counterpart. -/
theorem axis_restore_segment (g h : ℝ ≃o ℝ) {s t : Segment}
    (dir : s.vertical = t.vertical)
    (x : ∀ e : Bool, g (copyEndpoint false e s) = copyEndpoint false e t)
    (y : ∀ e : Bool, h (copyEndpoint true e s) = copyEndpoint true e t) :
    axisMap g h '' points s = points t := by
  have eq : (axisMap g h : Point → Point) = Prod.map g h := rfl
  rw [eq]
  cases hs : s.vertical
  · have ht : t.vertical = false := dir.symm.trans hs
    have lo := x false
    have hi := x true
    have level := y false
    simp [copyEndpoint, hs, ht] at lo hi level
    simp only [points, hs, ht, Bool.false_eq_true, if_false, trace, Set.prodMap_image_prod,
      g.image_Icc, Set.image_singleton, lo, hi, level]
  · have ht : t.vertical = true := dir.symm.trans hs
    have lo := y false
    have hi := y true
    have level := x false
    simp [copyEndpoint, hs, ht] at lo hi level
    simp only [points, hs, ht, if_true, Set.prodMap_image_prod,
      h.image_Icc, Set.image_singleton, lo, hi, level]

/-- Keep one representative copy per retained index. The original strict
orders on both axes determine an inverse change of coordinates fixing the frame. -/
theorem restore_selected_copies {ι : Type} {V R : Finset ι} {B : Box ℝ}
    {S T : ι → Segment} (size : proper B) (free : Free S V B) (retained : R ⊆ V)
    (inside : ∀ i ∈ R, points (T i) ⊆ openBox B)
    (direction : ∀ i ∈ R, (T i).vertical = (S i).vertical)
    (order : ∀ i ∈ R, ∀ j ∈ R, ∀ axis e f : Bool,
      copyEndpoint axis e (S i) < copyEndpoint axis f (S j) →
        copyEndpoint axis e (T i) < copyEndpoint axis f (T j)) :
    ∃ g h : ℝ ≃o ℝ, piecewise g ∧ piecewise h ∧
      (∀ x ∉ Set.Ioo B.x.lo B.x.hi, g x = x) ∧ (∀ y ∉ Set.Ioo B.y.lo B.y.hi, h y = y) ∧
      (axisMap g h '' boxSet B = boxSet B) ∧
      ∀ i ∈ R, axisMap g h '' points (T i) = points (S i) := by
  classical
  let I := R.product (Finset.univ : Finset Bool)
  let interval (axis : Bool) := if axis then B.y else B.x
  let u (axis : Bool) (p : ι × Bool) := copyEndpoint axis p.2 (T p.1)
  let v (axis : Bool) (p : ι × Bool) := copyEndpoint axis p.2 (S p.1)
  have indices (p : ι × Bool) (hp : p ∈ I) : p.1 ∈ R := (Finset.mem_product.mp hp).1
  have member (i : ι) (hi : i ∈ R) (e : Bool) : (i, e) ∈ I :=
    Finset.mem_product.mpr ⟨hi, Finset.mem_univ e⟩
  have same (axis : Bool) (p : ι × Bool) (hp : p ∈ I) (q : ι × Bool) (hq : q ∈ I)
      (eq : v axis p = v axis q) : u axis p = u axis q := by
    have index : p.1 = q.1 := by
      by_contra ne
      have pOriginal := copyEndpoint_mem_heights axis p.2 (S p.1)
      have qOriginal := copyEndpoint_mem_heights axis q.2 (S q.1)
      have d : Disjoint (heights (if axis then S p.1 else turn (S p.1)))
          (heights (if axis then S q.1 else turn (S q.1))) := by
        cases axis
        · exact free.distinctX (retained (indices p hp)) (retained (indices q hq)) ne
        · exact free.distinctY (retained (indices p hp)) (retained (indices q hq)) ne
      have eq' : copyEndpoint axis p.2 (S p.1) = copyEndpoint axis q.2 (S q.1) := eq
      exact Set.disjoint_left.mp d pOriginal (eq'.symm ▸ qOriginal)
    obtain ⟨i, e⟩ := p
    obtain ⟨j, f⟩ := q
    change i = j at index
    subst j
    change copyEndpoint axis e (S i) = copyEndpoint axis f (S i) at eq
    change copyEndpoint axis e (T i) = copyEndpoint axis f (T i)
    rw [copyEndpoint, copyEndpoint, direction i (indices (i, e) hp)]
    by_cases tangential : (S i).vertical = axis
    · simp only [copyEndpoint, if_pos tangential] at eq
      have sameEnd : e = f := by
        cases e <;> cases f <;> try rfl
        · exact ((S i).length_pos.ne eq).elim
        · exact ((S i).length_pos.ne eq.symm).elim
      rw [sameEnd]
    · simp only [if_neg tangential]
  have maps (axis : Bool) :
      ∃ g : ℝ ≃o ℝ, piecewise g ∧
        (∀ x ∉ Set.Ioo (interval axis).lo (interval axis).hi, g x = x) ∧
        ∀ p ∈ I, g (u axis p) = v axis p := by
    have positive : (interval axis).lo < (interval axis).hi := by
      cases axis
      · exact size.1
      · exact size.2
    refine restore_axis_samples I (u axis) (v axis) positive ?_ ?_ (same axis) ?_
    · intro p hp
      cases axis
      · exact copyEndpoint_mem_frame (inside _ (indices p hp)) false p.2
      · exact copyEndpoint_mem_frame (inside _ (indices p hp)) true p.2
    · intro p hp
      cases axis
      · exact copyEndpoint_mem_frame (free.inside _ (retained (indices p hp))) false p.2
      · exact copyEndpoint_mem_frame (free.inside _ (retained (indices p hp))) true p.2
    · intro p hp q hq h
      exact order _ (indices p hp) _ (indices q hq) axis p.2 q.2 h
  obtain ⟨g, gp, gf, gx⟩ := maps false
  obtain ⟨h, hp, hf, gy⟩ := maps true
  change ∀ x ∉ Set.Ioo B.x.lo B.x.hi, g x = x at gf
  change ∀ y ∉ Set.Ioo B.y.lo B.y.hi, h y = y at hf
  refine ⟨g, h, gp, hp, gf, hf, ?_, ?_⟩
  · rw [axis_box_image, gf _ (fun hh => hh.1.false), gf _ (fun hh => hh.2.false),
      hf _ (fun hh => hh.1.false), hf _ (fun hh => hh.2.false)]
  · intro i hi
    exact axis_restore_segment g h (direction i hi) (fun e => gx (i, e) (member i hi e))
      (fun e => gy (i, e) (member i hi e))

end Lax610153Proofs
