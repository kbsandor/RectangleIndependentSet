import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Set.Defs

namespace Lax610153Proofs

theorem clamp_cross {l r x y : ℝ} (hx : x ∈ Set.Ioo l r) :
    (max l (min y r) < x ↔ y < x) ∧ (x < max l (min y r) ↔ x < y) ∧
      (max l (min y r) = x ↔ y = x) := by
  have hlt : max l (min y r) < x ↔ y < x := by
    rw [max_lt_iff, min_lt_iff]
    exact ⟨fun h => h.2.resolve_right (not_lt_of_ge hx.2.le), fun h => ⟨hx.1, Or.inl h⟩⟩
  have hgt : x < max l (min y r) ↔ x < y := by
    rw [lt_max_iff, lt_min_iff]
    exact ⟨fun h => (h.resolve_left (not_lt_of_ge hx.1.le)).1, fun h => Or.inr ⟨h, hx.2⟩⟩
  refine ⟨hlt, hgt, ?_⟩
  constructor
  · intro heq
    refine le_antisymm (le_of_not_gt ?_) (le_of_not_gt ?_)
    · intro h
      exact (ne_of_lt (hgt.mpr h)) heq.symm
    · intro h
      exact (ne_of_lt (hlt.mpr h)) heq
  · rintro rfl
    rw [min_eq_left hx.2.le, max_eq_right hx.1.le]

theorem clamp_increasing {l r : ℝ} (_h : l ≤ r) :
    Monotone (fun x : ℝ => max l (min x r)) := by
  intro x y hxy
  exact max_le_max_left _ (min_le_min_right _ hxy)

/-- At the clamp endpoints, equality includes the entire corresponding tail. -/
theorem clamp_at_bounds {l r y : ℝ} (h : l < r) :
    (max l (min y r) = l ↔ y ≤ l) ∧ (max l (min y r) = r ↔ r ≤ y) := by
  constructor
  · constructor
    · intro heq
      have hmin : min y r ≤ l := (le_max_right _ _).trans heq.le
      exact (min_le_iff.mp hmin).resolve_right h.not_ge
    · intro hy
      exact max_eq_left ((min_le_left _ _).trans hy)
  · constructor
    · intro heq
      have hmax : r ≤ max l (min y r) := heq.ge
      exact ((le_max_iff.mp hmax).resolve_left h.not_ge).trans (min_le_left _ _)
    · intro hy
      rw [min_eq_right hy, max_eq_right h.le]

/-- For an arm based at `base`, the sweep's transverse coordinate is `y`.
The other coordinate `x` must pass the tip. The same rule applies with the
axes exchanged. -/
theorem clamp_arm_condition {l r b t tip base x y : ℝ} (hbase : base ∈ Set.Ioo b t) :
    (max b (min y t) = base ↔ y = base) ∧
      (tip < max l (min x r) ↔ tip < l ∨ (tip < x ∧ tip < r)) := by
  exact ⟨(clamp_cross hbase).2.2, by rw [lt_max_iff, lt_min_iff]⟩

end Lax610153Proofs
