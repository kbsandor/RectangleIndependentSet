import Mathlib.Data.Int.Init
import Mathlib.Data.Real.Basic
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Interval.Set.Defs

namespace Lax610153Proofs

/-- A point in an increasing orbit gap moves forwards, and the segment
between that point and the starting orbit point contains no fixed point. -/
theorem orbit_side (h : ℝ ≃o ℝ) (f : ℤ → ℝ) (step : ∀ i, f (i + 1) = h (f i))
    (inc : StrictMono f) (x : ℝ) (i : ℤ) (hx : x ∈ Set.Ico (f i) (f (i + 1))) :
    x < h x ∧ ∀ y ∈ Set.Icc (min (f 0) x) (max (f 0) x), h y ≠ y := by
  constructor
  · have lower : f (i + 1) ≤ h x := by
      rw [step i]
      exact h.monotone hx.1
    exact hx.2.trans_le lower
  · intro y hy fixed
    have across (k : ℤ) : f (k + 1) ≤ y ↔ f k ≤ y := by
      calc
        f (k + 1) ≤ y ↔ h (f k) ≤ h y := by rw [step k, fixed]
        _ ↔ f k ≤ y := h.le_iff_le
    have same (k : ℤ) : f k ≤ y ↔ f 0 ≤ y := by
      refine Int.inductionOn' (motive := fun j => f j ≤ y ↔ f 0 ≤ y) k 0 Iff.rfl ?_ ?_
      · exact fun j _ ih => (across j).trans ih
      · intro j _ ih
        have back : f j ≤ y ↔ f (j - 1) ≤ y := by
          simpa only [sub_add_cancel] using across (j - 1)
        exact back.symm.trans ih
    have ne : y ≠ f 0 := by
      intro eq
      have move : f 0 < f (0 + 1) := inc (by decide : (0 : ℤ) < 0 + 1)
      rw [step 0, ← eq, fixed] at move
      exact (lt_irrefl _ move)
    by_cases hy0 : y ≤ f 0
    · have below : y < f 0 := lt_of_le_of_ne hy0 ne
      have xy : x ≤ y := (min_le_iff.mp hy.1).resolve_left (not_le_of_gt below)
      exact below.not_ge ((same i).mp (hx.1.trans xy))
    · have yx : y ≤ x := (le_max_iff.mp hy.2).resolve_left hy0
      have upper : f (i + 1) ≤ y := (same (i + 1)).mpr (le_of_not_ge hy0)
      exact (yx.trans_lt hx.2).not_ge upper

end Lax610153Proofs
