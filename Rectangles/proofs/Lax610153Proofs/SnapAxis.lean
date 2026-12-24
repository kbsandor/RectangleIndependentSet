import Lax610153.GridDescriptions
import Lax610153Proofs.Interpolate
import Lax610153Proofs.Ranking

namespace Lax610153Proofs

open Lax610153.GridDescriptions Lax610153.Ranking

/-- Snap the selected coordinates to equally spaced positions between consecutive integers. -/
theorem snap_axis (n : ℕ) (S : Finset ℝ) (sz : S.card ≤ n) :
    ∃ g : ℝ ≃o ℝ,
      (∀ i : ℤ, -1 ≤ i → i ≤ 2 * (n : ℤ) → g (i : ℝ) = (i : ℝ)) ∧
      ∀ x ∈ S, ∃ i : ℤ, coord n i = g x := by
  classical
  let fixed : Finset ℝ := (Finset.Icc (-1 : ℤ) (2 * (n : ℤ))).image fun i : ℤ => (i : ℝ)
  let X := S ∪ fixed
  let offset (x : ℝ) : ℤ := if x = (⌊x⌋ : ℝ) then 0 else (rank S x : ℤ) + 1
  let index (x : ℝ) : ℤ := ⌊x⌋ * scale n + offset x
  let move (x : ℝ) := coord n (index x)
  have pos : 0 < (scale n : ℝ) := by simp [scale, add_pos_of_nonneg_of_pos]
  have value (x : ℝ) : move x = (⌊x⌋ : ℝ) + (offset x : ℝ) / (scale n : ℝ) := by
    simp only [move, coord, index, Int.cast_add, Int.cast_mul, add_div]
    rw [mul_div_cancel_right₀ _ pos.ne']
  have snap_int (i : ℤ) : move (i : ℝ) = (i : ℝ) := by
    simp [value, offset, Int.floor_intCast]
  have selected {x : ℝ} (hx : x ∈ X) (nonint : x ≠ (⌊x⌋ : ℝ)) : x ∈ S := by
    rcases Finset.mem_union.mp hx with hs | hi
    · exact hs
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hi
      exact (nonint (by simp)).elim
  have offset_bounds {x : ℝ} (hx : x ∈ X) : 0 ≤ offset x ∧ offset x < scale n := by
    by_cases int : x = (⌊x⌋ : ℝ)
    · simp only [offset, if_pos int, scale]
      omega
    · have rankBound := lt_of_lt_of_le (rank_lt_card (selected hx int)) sz
      simp only [offset, if_neg int, scale]
      omega
  have bounds {x : ℝ} (hx : x ∈ X) : (⌊x⌋ : ℝ) ≤ move x ∧ move x < (⌊x⌋ : ℝ) + 1 := by
    obtain ⟨lo, hi⟩ := offset_bounds hx
    rw [value]
    constructor
    · exact le_add_of_nonneg_right (div_nonneg (by exact_mod_cast lo) pos.le)
    · apply add_lt_add_right
      exact (div_lt_one pos).mpr (by exact_mod_cast hi)
  have increasing : ∀ x ∈ X, ∀ y ∈ X, x < y → move x < move y := by
    intro x hx y hy xy
    rcases lt_or_eq_of_le (Int.floor_mono xy.le) with floors | floors
    · have step : ⌊x⌋ + 1 ≤ ⌊y⌋ := by omega
      have stepReal : (⌊x⌋ : ℝ) + 1 ≤ (⌊y⌋ : ℝ) := by exact_mod_cast step
      exact (bounds hx).2.trans_le (stepReal.trans (bounds hy).1)
    · have yNonint : y ≠ (⌊y⌋ : ℝ) := by
        intro h
        have lo := Int.floor_le x
        rw [floors, ← h] at lo
        exact (not_lt_of_ge lo) xy
      have hOffset : offset x < offset y := by
        by_cases xInt : x = (⌊x⌋ : ℝ)
        · simp only [offset, if_pos xInt, if_neg yNonint]
          omega
        · have hr := rank_lt_of_lt (selected hx xInt) xy
          simp only [offset, if_neg xInt, if_neg yNonint]
          omega
      rw [value, value, floors]
      have offsetReal : (offset x : ℝ) < (offset y : ℝ) := by exact_mod_cast hOffset
      exact add_lt_add_right (div_lt_div_of_pos_right offsetReal pos) _
  let events := X.image fun x => (x, move x)
  obtain ⟨f, mono, onto, agrees, -⟩ := interpolate_events events (by
    intro p hp q hq ne
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hq
    rcases lt_trichotomy x y with lt | eq | gt
    · exact Or.inl ⟨lt, increasing x hx y hy lt⟩
    · subst y
      exact (ne rfl).elim
    · exact Or.inr ⟨gt, increasing y hy x hx gt⟩)
  have interpolation {x : ℝ} (hx : x ∈ X) : f x = move x :=
    agrees (x, move x) (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
  refine ⟨StrictMono.orderIsoOfRightInverse f mono _ (Function.rightInverse_surjInv onto), ?_, ?_⟩
  · intro i low high
    have mem : (i : ℝ) ∈ X := Finset.mem_union.mpr (Or.inr
      (Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr ⟨low, high⟩, rfl⟩))
    exact (interpolation mem).trans (snap_int i)
  · intro x hx
    exact ⟨index x, (interpolation (Finset.mem_union.mpr (Or.inl hx))).symm⟩

end Lax610153Proofs
