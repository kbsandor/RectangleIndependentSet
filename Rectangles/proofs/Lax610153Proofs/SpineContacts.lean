import Lax610153.Spines
import Mathlib.Data.Set.Finite.Lattice

namespace Lax610153Proofs
open Lax610153.Spines Lax610153.Ranking Lax610153.Definitions

variable {ι : Type} {S : ι → Segment} {A : Finset ι} {B : Box ℝ} {O : Region}
  {G : Choice} {a b c l r y : ℝ} {i j : ι}

theorem mem_hits : i ∈ hits S A a b c ↔ i ∈ A ∧ Meets (S i) a b c := by
  classical
  exact Finset.mem_filter

theorem mem_crossings : i ∈ crossings S A a b c ↔ i ∈ A ∧ Crosses (S i) a b c := by
  classical
  exact Finset.mem_filter

theorem levels_finite (S : ι → Segment) (A : Finset ι) : (levels S A).Finite := by
  apply A.finite_toSet.biUnion
  intro i _
  unfold heights
  split
  · exact (Set.finite_singleton _).insert _
  · exact Set.finite_singleton _

theorem vertical_ends (hi : i ∈ A) (hv : (S i).vertical = true) :
    (S i).lo ∈ levels S A ∧ (S i).hi ∈ levels S A ∧
    (S i).level ∈ levels (turn ∘ S) A := by
  refine ⟨Set.mem_biUnion hi ?_, Set.mem_biUnion hi ?_, Set.mem_biUnion hi ?_⟩ <;>
    simp [heights, turn, hv]

theorem crossing_point {s : Segment} (h : Crosses s a b c) :
    (s.level, c) ∈ points s := by
  rw [points, if_pos h.1]
  exact ⟨rfl, h.2.2.1.le, h.2.2.2.le⟩

theorem crossings_hit : crossings S A a b c ⊆ hits S A a b c := by
  intro i hi
  obtain ⟨hi, h⟩ := mem_crossings.mp hi
  exact mem_hits.mpr ⟨hi, (S i).level, ⟨h.2.1.1.le, h.2.1.2.le⟩, crossing_point h⟩

/-- A contact not on the normal endpoint levels must be transverse.
If it is not an interior crossing, it is at a test endpoint. -/
theorem classify_contact {s : Segment} (hm : Meets s a b c) :
    Crosses s a b c ∨ (a, c) ∈ points s ∨ (b, c) ∈ points s ∨ c ∈ heights s := by
  obtain ⟨x, hx, hp⟩ := hm
  by_cases hv : s.vertical = true
  · have h : x = s.level ∧ c ∈ Set.Icc s.lo s.hi := by
      simpa [points, hv] using hp
    rcases hx.1.eq_or_lt with e | ha
    · exact Or.inr (Or.inl (e.symm ▸ hp))
    rcases hx.2.eq_or_lt with e | hb
    · exact Or.inr (Or.inr (Or.inl (e ▸ hp)))
    rcases h.2.1.eq_or_lt with e | hl
    · exact Or.inr (Or.inr (Or.inr (by simp [heights, hv, e])))
    rcases h.2.2.eq_or_lt with e | hr
    · exact Or.inr (Or.inr (Or.inr (by simp [heights, hv, e])))
    exact Or.inl ⟨hv, h.1 ▸ (show x ∈ Set.Ioo a b from ⟨ha, hb⟩), hl, hr⟩
  · have h : x ∈ Set.Icc s.lo s.hi ∧ c = s.level := by
      simpa [points, trace, hv] using hp
    exact Or.inr (Or.inr (Or.inr (by simp [heights, hv, h.2])))

theorem generic_hits (hy : y ∉ levels S A) (hl : l ∉ levels (turn ∘ S) A)
    (hr : r ∉ levels (turn ∘ S) A) : hits S A l r y = crossings S A l r y := by
  apply Finset.Subset.antisymm _ crossings_hit
  intro i hi
  obtain ⟨hi, hm⟩ := mem_hits.mp hi
  have miss (x : ℝ) (hx : x ∉ levels (turn ∘ S) A) : (x, y) ∉ points (S i) := by
    intro hp
    by_cases hv : (S i).vertical = true
    · have he : x = (S i).level := by
        rw [points, if_pos hv] at hp
        exact hp.1
      exact hx (he.symm ▸ (vertical_ends hi hv).2.2)
    · apply hy
      apply Set.mem_biUnion hi
      have he : y = (S i).level := by
        rw [points, if_neg hv] at hp
        exact hp.2
      simp [heights, hv, he]
  rcases classify_contact hm with h | h | h | h
  · exact mem_crossings.mpr ⟨hi, h⟩
  · exact (miss l hl h).elim
  · exact (miss r hr h).elim
  · exact (hy (Set.mem_biUnion hi h)).elim

/-- Two different vertical segments cannot have a common endpoint height. -/
theorem distinct_ends (hF : Free S A B) (hi : i ∈ A) (hj : j ∈ A)
    (vi : (S i).vertical = true) (vj : (S j).vertical = true) : (S i).lo ≠ (S j).hi := by
  intro e
  by_cases h : i = j
  · subst j
    exact (S i).length_pos.ne e
  exact Set.disjoint_left.mp (hF.distinctY hi hj h)
    (show (S i).lo ∈ heights (S i) by simp [heights, vi])
    (by simp [heights, vj, e])

end Lax610153Proofs
