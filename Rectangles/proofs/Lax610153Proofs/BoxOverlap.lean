import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Set.Infinite

namespace Lax610153Proofs

/-- Overlapping open intervals with no endpoint strictly inside the other have equal endpoints. -/
theorem framed_interval_unique {a b c d x : ℝ} (h : x ∈ Set.Ioo a b) (h' : x ∈ Set.Ioo c d)
    (ac : a ∉ Set.Ioo c d) (bc : b ∉ Set.Ioo c d) (ca : c ∉ Set.Ioo a b) (da : d ∉ Set.Ioo a b) :
    a = c ∧ b = d := by
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · exact le_of_not_gt fun hca => ac ⟨hca, h.1.trans h'.2⟩
  · exact le_of_not_gt fun hac => ca ⟨hac, h'.1.trans h.2⟩
  · exact le_of_not_gt fun hdb => da ⟨h.1.trans h'.2, hdb⟩
  · exact le_of_not_gt fun hbd => bc ⟨h'.1.trans h.2, hbd⟩

/-- An open neighborhood of either endpoint meets the open interval. -/
theorem framed_interval_side {a b x : ℝ} (hab : a < b) (hx : x = a ∨ x = b) {l r : ℝ}
    (hl : l < x) (hr : x < r) : ∃ t ∈ Set.Ioo a b, t ∈ Set.Ioo l r := by
  rcases hx with rfl | rfl
  · obtain ⟨t, hat, ht⟩ := exists_between (lt_min_iff.mpr ⟨hab, hr⟩)
    obtain ⟨htb, htr⟩ := lt_min_iff.mp ht
    exact ⟨t, ⟨hat, htb⟩, ⟨hl.trans hat, htr⟩⟩
  · obtain ⟨t, ht, htb⟩ := exists_between (max_lt_iff.mpr ⟨hab, hl⟩)
    obtain ⟨hat, hlt⟩ := max_lt_iff.mp ht
    exact ⟨t, ⟨hat, htb⟩, ⟨hlt, htb.trans hr⟩⟩

/-- A nondegenerate vertical side cannot be covered by finitely many horizontal levels alone. -/
theorem level_of_side {X Y : Set ℝ} (hy : Y.Finite) {a b x : ℝ} (hab : a < b)
    (h : ∀ t ∈ Set.Icc a b, x ∈ X ∨ t ∈ Y) : x ∈ X := by
  by_contra hx
  have hsubset : Set.Icc a b ⊆ Y := fun t ht => (h t ht).resolve_left hx
  exact (Set.Icc_infinite hab) (hy.subset hsubset)

end Lax610153Proofs
