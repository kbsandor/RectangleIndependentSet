import Lax610153.LinkChains
import Lax610153.Shells
import Mathlib.Order.Interval.Set.UnorderedInterval

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.Ranking Lax610153.Regions
open Lax610153.Shells Lax610153.LinkChains

/-- The exit endpoint of a directed interval lies strictly before the
target, and the remaining interval meets the original interval only there. -/
private theorem trim_coordinate {l r a b : ℝ}
    (inside : a ∈ Set.Icc l r) (outside : b ∉ Set.Icc l r) (ne : a ≠ b) :
    ∃ u ∈ Set.uIcc a b, u ≠ b ∧ u ∈ Set.Icc l r ∧ (u = l ∨ u = r) ∧
      ∀ z ∈ Set.uIcc u b, z ∈ Set.Icc l r → z = u := by
  rcases lt_or_gt_of_ne ne with forward | backward
  · have rBefore : r < b := lt_of_not_ge fun lt =>
      outside ⟨inside.1.trans forward.le, lt⟩
    have between : r ∈ Set.uIcc a b := by
      rw [Set.uIcc_of_le forward.le]
      exact ⟨inside.2, rBefore.le⟩
    refine ⟨r, between, rBefore.ne, ⟨inside.1.trans inside.2, le_rfl⟩, Or.inr rfl, ?_⟩
    intro z hz inBox
    rw [Set.uIcc_of_le rBefore.le] at hz
    exact le_antisymm inBox.2 hz.1
  · have bBefore : b < l := lt_of_not_ge fun lt =>
      outside ⟨lt, backward.le.trans inside.2⟩
    have between : l ∈ Set.uIcc a b := by
      rw [Set.uIcc_comm, Set.uIcc_of_le backward.le]
      exact ⟨bBefore.le, inside.1⟩
    refine ⟨l, between, bBefore.ne.symm, ⟨le_rfl, inside.1.trans inside.2⟩, Or.inl rfl, ?_⟩
    intro z hz inBox
    rw [Set.uIcc_comm, Set.uIcc_of_le bBefore.le] at hz
    exact le_antisymm hz.2 inBox.1

private theorem trim_box_link {Q : Box ℝ} {a b : Point} (axis : aligned a b) (ne : a ≠ b)
    (ha : a ∈ boxSet Q) (hb : b ∉ boxSet Q) :
    ∃ u ∈ Set.uIcc a b, u ≠ b ∧ u ∈ boxSet Q ∧ u ∉ interior (boxSet Q) ∧
      ∀ z ∈ Set.uIcc u b, z ∈ boxSet Q → z = u := by
  rcases axis with vert | horiz
  · have outside : b.2 ∉ Set.Icc Q.y.lo Q.y.hi := fun h => hb ⟨vert ▸ ha.1, h⟩
    have vertical : a.2 ≠ b.2 := fun eq => ne (Prod.ext vert eq)
    obtain ⟨y, hy, yNe, yIn, side, last⟩ := trim_coordinate ha.2 outside vertical
    let u : Point := (a.1, y)
    have link : u ∈ Set.uIcc a b := by
      rw [Set.uIcc_prod_eq]
      exact ⟨by simp [← vert, u], hy⟩
    refine ⟨u, link, fun eq => yNe (congrArg Prod.snd eq), ⟨ha.1, yIn⟩, ?_, ?_⟩
    · rw [boxSet, interior_prod_eq, interior_Icc, interior_Icc]
      intro inside
      rcases side with eq | eq
      · exact inside.2.1.ne eq.symm
      · exact inside.2.2.ne eq
    · intro z hz inside
      rw [Set.uIcc_prod_eq] at hz
      have first : z.1 = a.1 := by simpa [u, ← vert] using hz.1
      exact Prod.ext first (last z.2 hz.2 inside.2)
  · have outside : b.1 ∉ Set.Icc Q.x.lo Q.x.hi := fun h => hb ⟨h, horiz ▸ ha.2⟩
    have horizontal : a.1 ≠ b.1 := fun eq => ne (Prod.ext eq horiz)
    obtain ⟨x, hx, xNe, xIn, side, last⟩ := trim_coordinate ha.1 outside horizontal
    let u : Point := (x, a.2)
    have link : u ∈ Set.uIcc a b := by
      rw [Set.uIcc_prod_eq]
      exact ⟨hx, by simp [← horiz, u]⟩
    refine ⟨u, link, fun eq => xNe (congrArg Prod.fst eq), ⟨xIn, ha.2⟩, ?_, ?_⟩
    · rw [boxSet, interior_prod_eq, interior_Icc, interior_Icc]
      intro inside
      rcases side with eq | eq
      · exact inside.1.1.ne eq.symm
      · exact inside.1.2.ne eq
    · intro z hz inside
      rw [Set.uIcc_prod_eq] at hz
      have second : z.2 = a.2 := by simpa [u, ← horiz] using hz.2
      exact Prod.ext (last z.1 hz.1 inside.1) second

/-- Trim the initial shell from a nontrivial directed link. The trimmed
endpoint remains on that shell and is outside every shell interior. -/
theorem trim_link {n : ℕ} {R : Fin n → Box ℕ} {V A : Family n} {F : Region}
    {Q : Fin n → Box ℝ} (h : ShellFamily R V F Q) (sub : A ⊆ V) {a b : Point}
    (axis : aligned a b) (ne : a ≠ b)
    (different : ∀ i ∈ A, a ∈ boxSet (Q i) → b ∉ boxSet (Q i)) :
    ∃ u ∈ Set.uIcc a b, u ≠ b ∧
      (∀ i ∈ A, a ∈ boxSet (Q i) → u ∈ boxSet (Q i)) ∧
      (u = a ∨ ∃ i ∈ A, a ∈ boxSet (Q i)) ∧
      (∀ i ∈ A, u ∉ interior (boxSet (Q i))) ∧
      (∀ i ∈ A, u ∈ boxSet (Q i) → ∀ z ∈ Set.uIcc u b, z ∈ boxSet (Q i) → z = u) := by
  classical
  have unique {i j : Fin n} (hi : i ∈ A) (hj : j ∈ A) {p : Point}
      (inI : p ∈ boxSet (Q i)) (inJ : p ∈ boxSet (Q j)) : i = j := by
    by_contra separate
    exact Set.disjoint_left.mp (h.separate (sub hi) (sub hj) separate) inI inJ
  by_cases start : ∃ i ∈ A, a ∈ boxSet (Q i)
  · obtain ⟨i, hi, aIn⟩ := start
    obtain ⟨u, hu, notEnd, uIn, perimeter, last⟩ :=
      trim_box_link axis ne aIn (different i hi aIn)
    refine ⟨u, hu, notEnd, ?_, Or.inr ⟨i, hi, aIn⟩, ?_, ?_⟩
    · intro j hj atStart
      exact unique hi hj aIn atStart ▸ uIn
    · intro j hj inside
      have same := unique hi hj uIn (interior_subset inside)
      exact perimeter (same.symm ▸ inside)
    · intro j hj contains z hz atZ
      have same := unique hi hj uIn contains
      exact last z hz (same.symm ▸ atZ)
  · refine ⟨a, Set.left_mem_uIcc, ne, ?_, Or.inl rfl, ?_, ?_⟩
    · exact fun _ _ inside => inside
    · exact fun i hi inside => start ⟨i, hi, interior_subset inside⟩
    · exact fun i hi inside _ _ _ => (start ⟨i, hi, inside⟩).elim

end Lax610153Proofs
