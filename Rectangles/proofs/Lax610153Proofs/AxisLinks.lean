import Lax610153.Definitions
import Mathlib.Order.Interval.Set.UnorderedInterval

namespace Lax610153Proofs
open Lax610153.Definitions

private theorem fixed_first {a b p : Point} (same : a.1 = b.1) (hp : p ∈ Set.uIcc a b) :
    p.1 = a.1 := by
  rw [Set.uIcc_prod_eq] at hp
  simpa [← same] using hp.1

private theorem fixed_second {a b p : Point} (same : a.2 = b.2) (hp : p ∈ Set.uIcc a b) :
    p.2 = a.2 := by
  rw [Set.uIcc_prod_eq] at hp
  simpa [← same] using hp.2

/-- Every subinterval of an axis link is itself an axis link. -/
theorem axis_interval {a b : Point} (h : a.1 = b.1 ∨ a.2 = b.2)
    {p q : Point} (hp : p ∈ Set.uIcc a b) (hq : q ∈ Set.uIcc a b) :
    (p.1 = q.1 ∨ p.2 = q.2) ∧ Set.uIcc p q ⊆ Set.uIcc a b := by
  refine ⟨h.imp (fun same => (fixed_first same hp).trans (fixed_first same hq).symm)
    (fun same => (fixed_second same hp).trans (fixed_second same hq).symm),
    Set.uIcc_subset_uIcc hp hq⟩

/-- Adjacent axis links that meet away from their joint can be replaced
by a single link lying in their union. -/
theorem axis_overlap {a b c : Point}
    (ab : a.1 = b.1 ∨ a.2 = b.2) (bc : b.1 = c.1 ∨ b.2 = c.2)
    {p : Point} (hp : p ∈ Set.uIcc a b ∩ Set.uIcc b c) (ne : p ≠ b) :
    (a.1 = c.1 ∨ a.2 = c.2) ∧ Set.uIcc a c ⊆ Set.uIcc a b ∪ Set.uIcc b c := by
  rcases ab with ab | ab <;> rcases bc with bc | bc
  · have ac := ab.trans bc
    refine ⟨Or.inl ac, fun z hz => ?_⟩
    have x := fixed_first ac hz
    rw [Set.uIcc_prod_eq] at hz
    rcases Set.uIcc_subset_uIcc_union_uIcc (b := b.2) hz.2 with before | after
    · exact Or.inl (by rw [Set.uIcc_prod_eq]; exact ⟨by simp [← ab, x], before⟩)
    · exact Or.inr (by rw [Set.uIcc_prod_eq]; exact ⟨by simp [← bc, ← ab, x], after⟩)
  · exact (ne (Prod.ext ((fixed_first ab hp.1).trans ab) (fixed_second bc hp.2))).elim
  · exact (ne (Prod.ext (fixed_first bc hp.2) ((fixed_second ab hp.1).trans ab))).elim
  · have ac := ab.trans bc
    refine ⟨Or.inr ac, fun z hz => ?_⟩
    have y := fixed_second ac hz
    rw [Set.uIcc_prod_eq] at hz
    rcases Set.uIcc_subset_uIcc_union_uIcc (b := b.1) hz.1 with before | after
    · exact Or.inl (by rw [Set.uIcc_prod_eq]; exact ⟨before, by simp [← ab, y]⟩)
    · exact Or.inr (by rw [Set.uIcc_prod_eq]; exact ⟨after, by simp [← bc, ← ab, y]⟩)

end Lax610153Proofs
