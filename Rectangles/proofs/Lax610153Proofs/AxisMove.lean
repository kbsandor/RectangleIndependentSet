import Lax610153Proofs.Interpolate
import Lax610153Proofs.LinearPieces
import Mathlib.Order.Monotone.Union
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Small independent coordinate changes of the frame
-/

namespace Lax610153Proofs
open Lax610153.Schedules

private theorem translation_tails (g : ℝ ≃o ℝ) (aff : formulas g) {a b : ℝ}
    (ab : a ≤ b) :
    ∃ h : ℝ ≃o ℝ, formulas h ∧ (∀ x ∈ Set.Icc a b, h x = g x) ∧
      (∀ x ≤ a, h x = x + (g a - a)) ∧ (∀ x ≥ b, h x = x + (g b - b)) := by
  classical
  let h (x : ℝ) := if x < a then x + (g a - a) else if b < x then x + (g b - b) else g x
  have mid (x : ℝ) (hx : x ∈ Set.Icc a b) : h x = g x := by
    simp only [h, if_neg hx.1.not_gt, if_neg hx.2.not_gt]
  have left (x : ℝ) (hx : x ≤ a) : h x = x + (g a - a) := by
    rcases hx.lt_or_eq with lt | eq
    · simp only [h, if_pos lt]
    · subst x
      rw [mid a ⟨le_rfl, ab⟩, add_sub_cancel a (g a)]
  have right (x : ℝ) (hx : b ≤ x) : h x = x + (g b - b) := by
    rcases hx.lt_or_eq with lt | rfl
    · simp only [h, if_neg (ab.trans lt.le).not_gt, if_pos lt]
    · rw [mid b ⟨ab, le_rfl⟩, add_sub_cancel b (g b)]
  have leftMono : StrictMonoOn h (Set.Iic a) := by
    intro x hx y hy xy
    rw [left x hx, left y hy]
    linarith
  have midMono : StrictMonoOn h (Set.Icc a b) := by
    intro x hx y hy xy
    rw [mid x hx, mid y hy]
    exact g.strictMono xy
  have rightMono : StrictMonoOn h (Set.Ici b) := by
    intro x hx y hy xy
    rw [right x hx, right y hy]
    linarith
  have join : Set.Iic a ∪ Set.Icc a b = Set.Iic b := by
    ext x
    change (x ≤ a ∨ a ≤ x ∧ x ≤ b) ↔ x ≤ b
    exact ⟨fun h => h.elim (fun xa => xa.trans ab) And.right,
      fun xb => (le_total x a).imp_right fun ax => ⟨ax, xb⟩⟩
  have mono : StrictMono h := by
    have lower := leftMono.union midMono isGreatest_Iic (isLeast_Icc ab)
    rw [join] at lower
    exact lower.Iic_union_Ici rightMono
  have onto : Function.Surjective h := by
    intro y
    by_cases early : y < g a
    · refine ⟨y - (g a - a), (left _ (by linarith)).trans (sub_add_cancel _ _)⟩
    by_cases late : g b < y
    · refine ⟨y - (g b - b), (right _ (by linarith)).trans (sub_add_cancel _ _)⟩
    obtain ⟨x, rfl⟩ := g.surjective y
    exact ⟨x, mid x ⟨g.le_iff_le.mp (le_of_not_gt early), g.le_iff_le.mp (le_of_not_gt late)⟩⟩
  let o := StrictMono.orderIsoOfSurjective h mono onto
  refine ⟨o, ?_, mid, left, right⟩
  obtain ⟨R, each⟩ := aff
  refine ⟨insert (1, g a - a) (insert (1, g b - b) R), ?_⟩
  intro t
  rcases lt_or_ge t a with early | al
  · exact ⟨(1, g a - a), Finset.mem_insert_self _ _, one_ne_zero,
      by change h t = 1 * t + (g a - a); rw [one_mul]; exact left t early.le⟩
  rcases lt_or_ge b t with late | ub
  · exact ⟨(1, g b - b), Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), one_ne_zero,
      by change h t = 1 * t + (g b - b); rw [one_mul]; exact right t late.le⟩
  obtain ⟨p, hp, nonzero, eq⟩ := each t
  exact ⟨p, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp), nonzero,
    (mid t ⟨al, ub⟩).trans eq⟩

/-- Extend a strictly increasing finite correspondence to a piecewise-affine
order isomorphism with slope one beyond its extreme sample points. -/
theorem finite_axis_interpolation (X : Finset ℝ) (f : ℝ → ℝ)
    (ordered : StrictMonoOn f (X : Set ℝ)) :
    ∃ g : ℝ ≃o ℝ, (∀ x ∈ X, g x = f x) ∧ formulas g ∧
      ∃ c d : ℝ, (∀ x, (∀ y ∈ X, x ≤ y) → g x = x + c) ∧
        ∀ x, (∀ y ∈ X, y ≤ x) → g x = x + d := by
  classical
  let P := X.image (fun x => (x, f x))
  have sorted : ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
      (p.1 < q.1 ∧ p.2 < q.2) ∨ (q.1 < p.1 ∧ q.2 < p.2) := by
    intro p hp q hq diff
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hq
    have ne : x ≠ y := fun e => diff (e ▸ rfl)
    exact (lt_or_gt_of_ne ne).imp (fun xy => ⟨xy, ordered hx hy xy⟩)
      (fun yx => ⟨yx, ordered hy hx yx⟩)
  obtain ⟨j, mono, onto, fit, R, each⟩ := interpolate_events P sorted
  let g := StrictMono.orderIsoOfSurjective j mono onto
  have atSamples (x : ℝ) (hx : x ∈ X) : g x = f x :=
    fit (x, f x) (Finset.mem_image_of_mem _ hx)
  have aff : formulas g := by
    refine ⟨R, ?_⟩
    intro x
    exact (each x).imp fun p hp => ⟨hp.1, hp.2.1.ne', hp.2.2⟩
  by_cases some : X.Nonempty
  · obtain ⟨a, ha, smallest⟩ := X.exists_min_image id some
    obtain ⟨b, hb, largest⟩ := X.exists_max_image id some
    obtain ⟨h, affh, same, left, right⟩ := translation_tails g aff (smallest b hb)
    refine ⟨h, fun x hx => (same x ⟨smallest x hx, largest x hx⟩).trans (atSamples x hx),
      affh, g a - a, g b - b, ?_, ?_⟩
    · exact fun x lower => left x (lower a ha)
    · exact fun x upper => right x (upper b hb)
  · refine ⟨OrderIso.refl ℝ, fun x hx => (some ⟨x, hx⟩).elim, ?_, 0, 0, ?_, ?_⟩
    · exact ⟨{(1, 0)}, fun t => ⟨(1, 0), Finset.mem_singleton_self _, one_ne_zero, by simp⟩⟩
    · simp
    · simp

private theorem finite_brackets {a b η : ℝ} (a_b : a ≤ b) (pos : 0 < η) :
    ∃ X : Finset ℝ, (∀ x ∈ X, x ∈ Set.Icc a b) ∧
      ∀ x ∈ Set.Icc a b, ∃ u ∈ X, ∃ v ∈ X, u ≤ x ∧ x ≤ v ∧
        x - u < 2 * η ∧ v - x < 2 * η := by
  classical
  let N (t : Set.Icc a b) := Set.Ioo (t.val - η) (t.val + η)
  obtain ⟨K, cov⟩ := isCompact_Icc.elim_finite_subcover N (fun _ => isOpen_Ioo) (by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, by change x - η < x ∧ x < x + η; constructor <;> linarith⟩)
  let u (t : Set.Icc a b) := max a (t.val - η)
  let v (t : Set.Icc a b) := min b (t.val + η)
  refine ⟨K.image u ∪ K.image v, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨le_max_left _ _, max_le a_b ((sub_le_self _ pos.le).trans t.property.2)⟩
    · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨le_min a_b (t.property.1.trans (le_add_of_nonneg_right pos.le)), min_le_left _ _⟩
  · intro x hx
    obtain ⟨t, ht, near⟩ := Set.mem_iUnion₂.mp (cov hx)
    change t.val - η < x ∧ x < t.val + η at near
    refine ⟨u t, Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht),
      v t, Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht),
      max_le hx.1 near.1.le, le_min hx.2 near.2.le, ?_, ?_⟩
    · dsimp [u]
      linarith [le_max_right a (t.val - η), near.2]
    · dsimp [v]
      linarith [min_le_right b (t.val + η), near.1]

private theorem finite_axis_separation (X : Finset ℝ) {a b : ℝ}
    (ha : a ∈ X) (hb : b ∈ X) (ab : a < b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ X, ∀ y ∈ X, x < y → δ ≤ y - x := by
  classical
  let P := (X.product X).filter (fun p => p.1 < p.2)
  have some : P.Nonempty := ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, ab⟩⟩
  obtain ⟨p, hp, minGap⟩ := P.exists_min_image (fun z => z.2 - z.1) some
  refine ⟨p.2 - p.1, sub_pos.mpr (Finset.mem_filter.mp hp).2, ?_⟩
  intro x hx y hy xy
  exact minGap (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, xy⟩)

private theorem choose_nearby_outside {E : Set ℝ} (count : E.Countable) {η : ℝ}
    (pos : 0 < η) (x : ℝ) : ∃ y : ℝ, |y - x| < η ∧ y ∉ E := by
  have ne := Set.nonempty_Ioo.mpr (show x - η < x + η by linarith)
  obtain ⟨y, near, avoids⟩ := dense_iff_inter_open.mp (count.dense_compl ℝ) _ isOpen_Ioo ne
  exact ⟨y, abs_lt.mpr ⟨by linarith [near.1], by linarith [near.2]⟩, avoids⟩

/-- A small increasing coordinate change fixes the frame and moves
each designated interior coordinate off the prescribed countable set. -/
theorem axis_perturbation {l r ε : ℝ} (lr : l < r) (positive : 0 < ε)
    (U : Finset ℝ) (inside : ∀ x ∈ U, x ∈ Set.Ioo l r) (E : Set ℝ) (count : E.Countable) :
    ∃ g : ℝ ≃o ℝ, formulas g ∧ piecewise g ∧ (∀ x ∉ Set.Ioo l r, g x = x) ∧
      (∀ x, |g x - x| < ε) ∧ ∀ x ∈ U, g x ∉ E := by
  classical
  let η := ε / 4
  have pos : 0 < η := by dsimp [η]; positivity
  obtain ⟨Y, yInside, brackets⟩ := finite_brackets lr.le pos
  let X := insert l (insert r (U ∪ Y))
  have hasL : l ∈ X := Finset.mem_insert_self _ _
  have hasR : r ∈ X := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hasU (x : ℝ) (hx : x ∈ U) : x ∈ X :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx))
  have hasY (x : ℝ) (hx : x ∈ Y) : x ∈ X :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ hx))
  have bounds (x : ℝ) (hx : x ∈ X) : x ∈ Set.Icc l r := by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨le_rfl, lr.le⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨lr.le, le_rfl⟩
    rcases Finset.mem_union.mp hx with hu | hy
    · exact Set.Ioo_subset_Icc_self (inside x hu)
    · exact yInside x hy
  obtain ⟨δ, dpos, separate⟩ := finite_axis_separation X hasL hasR lr
  let τ := min η (δ / 3)
  have tpos : 0 < τ := lt_min pos (by positivity)
  choose z near avoid using choose_nearby_outside count tpos
  let f (x : ℝ) := if x ∈ U then z x else x
  have move (x : ℝ) : |f x - x| < τ := by
    by_cases hx : x ∈ U
    · simpa only [f, if_pos hx] using near x
    · simpa only [f, if_neg hx, sub_self, abs_zero] using tpos
  have mono : StrictMonoOn f (X : Set ℝ) := by
    intro x hx y hy xy
    have bound := separate x hx y hy xy
    have lx := (abs_lt.mp (move x)).2
    have ry := (abs_lt.mp (move y)).1
    have small : τ ≤ δ / 3 := min_le_right _ _
    linarith
  obtain ⟨g, fit, affine, left, right, early, late⟩ := finite_axis_interpolation X f mono
  have leftNot : l ∉ U := fun hl => (inside l hl).1.false
  have rightNot : r ∉ U := fun hr => (inside r hr).2.false
  have leftFixed : g l = l := by simpa only [f, if_neg leftNot] using fit l hasL
  have rightFixed : g r = r := by simpa only [f, if_neg rightNot] using fit r hasR
  have leftZero : left = 0 := by
    have eq := early l (fun x hx => (bounds x hx).1)
    linarith
  have rightZero : right = 0 := by
    have eq := late r (fun x hx => (bounds x hx).2)
    linarith
  have fixed (x : ℝ) (hx : x ∉ Set.Ioo l r) : g x = x := by
    by_cases xl : x ≤ l
    · rw [early x (fun y hy => xl.trans (bounds y hy).1), leftZero, add_zero]
    · have rx : r ≤ x := le_of_not_gt fun xr => hx ⟨lt_of_not_ge xl, xr⟩
      rw [late x (fun y hy => (bounds y hy).2.trans rx), rightZero, add_zero]
  refine ⟨g, affine, affine_pieces g.continuous affine, fixed, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ Set.Ioo l r
    · obtain ⟨u, hu, v, hv, ux, xv, uNear, vNear⟩ :=
        brackets x (Set.Ioo_subset_Icc_self hx)
      have uImage := g.monotone ux
      have vImage := g.monotone xv
      rw [fit u (hasY u hu)] at uImage
      rw [fit v (hasY v hv)] at vImage
      have uMove := (abs_lt.mp (move u)).1
      have vMove := (abs_lt.mp (move v)).2
      have small : τ ≤ η := min_le_left _ _
      dsimp [η] at small uNear vNear
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    · simpa only [fixed x hx, sub_self, abs_zero] using positive
  · intro x hx
    rw [fit x (hasU x hx)]
    simpa only [f, if_pos hx] using avoid x

end Lax610153Proofs
