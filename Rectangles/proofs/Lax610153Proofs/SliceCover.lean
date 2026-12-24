import Lax610153Proofs.MotionParts

namespace Lax610153Proofs
open Lax610153.Shapes Lax610153.Slices

/-- Restricting the time interval can only shrink the swept region. -/
theorem part_mono {m : Motion} (valid : m.valid) {a b c d : ℝ}
    (ll : a ≤ b) (bc : b ≤ c) (cr : c ≤ d) : (m.part b c).region ⊆ (m.part a d).region := by
  rw [← part_join valid (ll.trans bc) cr, ← part_join valid ll bc]
  exact fun _ h => Or.inl (Or.inr h)

/-- Time intervals of zero length sweep the empty region. -/
theorem part_self (m : Motion) (a : ℝ) : (m.part a a).region = ∅ := by
  cases m <;> ext p <;> simp [Motion.part, Motion.region, band]

private theorem cover_left {ι : Type} {W : Set ι} (fin : W.Finite) (l r : ι → ℝ)
    {a b : ℝ} (ab : a < b) (cov : ∀ x ∈ Set.Ioo a b, ∃ i ∈ W, x ∈ Set.Icc (l i) (r i)) :
    ∃ i ∈ W, l i ≤ a ∧ a < r i := by
  let U : Set ι := {i ∈ W | a < r i}
  have finiteU : U.Finite := fin.subset (fun _ h => h.1)
  have nonempty : U.Nonempty := by
    obtain ⟨x, ax, xb⟩ := exists_between ab
    obtain ⟨i, hi, ends⟩ := cov x ⟨ax, xb⟩
    exact ⟨i, hi, ax.trans_le ends.2⟩
  obtain ⟨i, hi, least⟩ := Set.exists_min_image U l finiteU nonempty
  refine ⟨i, hi.1, ?_, hi.2⟩
  by_contra! late
  obtain ⟨x, ax, xend⟩ := exists_between (lt_min ab late)
  obtain ⟨j, hj, ends⟩ := cov x ⟨ax, xend.trans_le (min_le_left _ _)⟩
  have earlier := least j ⟨hj, ax.trans_le ends.2⟩
  exact (xend.trans_le (min_le_right _ _)).not_ge (earlier.trans ends.1)

/-- A finite closed-interval cover of the open time interval covers the
full swept region, including the ends of each nonempty slice. -/
theorem part_covered {ι : Type} {m : Motion} (valid : m.valid) (W : Set ι) (fin : W.Finite)
    (l r : ι → ℝ) {a b : ℝ} (ab : a ≤ b)
    (cov : ∀ x ∈ Set.Ioo a b, ∃ i ∈ W, x ∈ Set.Icc (l i) (r i)) :
    (m.part a b).region ⊆ ⋃ i ∈ W, (m.part (l i) (r i)).region := by
  rcases ab.eq_or_lt with equal | lt
  · subst b
    rw [part_self]
    exact Set.empty_subset _
  obtain ⟨i, hi, lower, upper⟩ := cover_left fin l r lt cov
  by_cases reach : b ≤ r i
  · intro p hp
    exact Set.mem_iUnion₂.mpr ⟨i, hi, part_mono valid lower ab reach hp⟩
  have next : r i < b := lt_of_not_ge reach
  have covRest : ∀ t ∈ Set.Ioo (r i) b, ∃ j ∈ W \ {i}, t ∈ Set.Icc (l j) (r j) := by
    intro t ht
    obtain ⟨j, hj, inside⟩ := cov t ⟨upper.trans ht.1, ht.2⟩
    have ne : j ≠ i := by
      rintro rfl
      exact ht.1.not_ge inside.2
    exact ⟨j, ⟨hj, fun h => ne (Set.mem_singleton_iff.mp h)⟩, inside⟩
  have tail := part_covered valid (W \ {i}) fin.sdiff l r next.le covRest
  rw [← part_join valid upper.le next.le]
  rintro p (hp | hp)
  · exact Set.mem_iUnion₂.mpr ⟨i, hi, part_mono valid lower upper.le le_rfl hp⟩
  · obtain ⟨j, hj, member⟩ := Set.mem_iUnion₂.mp (tail hp)
    exact Set.mem_iUnion₂.mpr ⟨j, hj.1, member⟩
termination_by W.ncard
decreasing_by exact Set.ncard_sdiff_singleton_lt_of_mem hi fin

end Lax610153Proofs
