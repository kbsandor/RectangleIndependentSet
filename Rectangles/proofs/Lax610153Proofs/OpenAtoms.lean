import Lax610153Proofs.Atoms
import Mathlib.Topology.Order.IntermediateValue

namespace Lax610153Proofs
open Lax610153.Intervals

private theorem singleton_cell_agrees {J W : Set ℝ} {e x y : ℝ}
    (choice : J ⊆ {e} ∨ Disjoint J {e}) (hx : x ∈ J) (hy : y ∈ J)
    (inW : y ∈ W) (eq : x = e) : x ∈ W := by
  have xe : x ∈ ({e} : Set ℝ) := Set.mem_singleton_iff.mpr eq
  have sub := choice.resolve_right fun dis => Set.disjoint_left.mp dis hx xe
  have ye := Set.mem_singleton_iff.mp (sub hy)
  exact (eq.trans ye.symm).symm ▸ inW

/-- The closed hulls and singleton endpoints of bounded intervals determine
a partition which also respects possibly excluded endpoints. -/
theorem open_atoms {α : Type} (D : Set α) (fin : D.Finite) (W : α → Set ℝ)
    {l r : ℝ} (lt : l < r)
    (spans : ∀ i ∈ D, (W i).Nonempty ∧ (W i).OrdConnected ∧ W i ⊆ Set.Icc l r) :
    ∃ I : Set (Set ℝ), I.Finite ∧ I.ncard ≤ 12 * D.ncard + 3 ∧
      (∀ J ∈ I, J.Nonempty ∧ J.OrdConnected) ∧ I.PairwiseDisjoint id ∧
      ⋃₀ I = Set.Icc l r ∧ ∀ J ∈ I, ∀ i ∈ D, J ⊆ W i ∨ Disjoint J (W i) := by
  classical
  let lo (i : α) := sInf (W i)
  let hi (i : α) := sSup (W i)
  let hull (i : α) := Set.Icc (lo i) (hi i)
  let S := D ×ˢ (Set.univ : Set (Fin 3))
  let tests (z : α × Fin 3) : Set ℝ :=
    if z.2 = 0 then hull z.1 else if z.2 = 1 then {lo z.1} else {hi z.1}
  have bounds (i : α) (mem : i ∈ D) : BddBelow (W i) ∧ BddAbove (W i) :=
    ⟨⟨l, fun _ hx => ((spans i mem).2.2 hx).1⟩, ⟨r, fun _ hx => ((spans i mem).2.2 hx).2⟩⟩
  have testIntervals (z : α × Fin 3) (mem : z ∈ S) : interval (tests z) := by
    by_cases first : z.2 = 0
    · have bh := bounds z.1 mem.1
      obtain ⟨x, hx⟩ := (spans z.1 mem.1).1
      exact ⟨lo z.1, hi z.1, (csInf_le bh.1 hx).trans (le_csSup bh.2 hx), by simp [tests, first, hull]⟩
    by_cases second : z.2 = 1
    · exact ⟨lo z.1, lo z.1, le_rfl, by simp [tests, second]⟩
    · exact ⟨hi z.1, hi z.1, le_rfl, by simp [tests, first, second]⟩
  obtain ⟨I, fi, count, order, apart, cover, agree⟩ :=
    atoms lt (fin.prod Set.finite_univ : S.Finite) tests testIntervals
  have size : S.ncard = D.ncard * 3 := by
    change (D ×ˢ (Set.univ : Set (Fin 3))).ncard = _
    rw [Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  refine ⟨I, fi, by rw [size] at count; omega, order, apart, cover, ?_⟩
  intro J hJ i hI
  by_cases meet : (J ∩ W i).Nonempty
  · obtain ⟨y, hyJ, hyW⟩ := meet
    have hb := bounds i hI
    have sub : W i ⊆ hull i := subset_Icc_csInf_csSup hb.1 hb.2
    have hHull : J ⊆ hull i ∨ Disjoint J (hull i) := by
      simpa [tests] using agree J hJ (i, 0) ⟨hI, Set.mem_univ _⟩
    have hSub := hHull.resolve_right fun dis => Set.disjoint_left.mp dis hyJ (sub hyW)
    left
    intro x hx
    have hxH := hSub hx
    rcases hxH.1.lt_or_eq with above | eq
    · rcases hxH.2.lt_or_eq with below | eq'
      · have conn : IsConnected (W i) := ⟨(spans i hI).1, (spans i hI).2.1.isPreconnected⟩
        exact conn.Ioo_csInf_csSup_subset hb.1 hb.2 ⟨above, below⟩
      · have hEnd : J ⊆ {hi i} ∨ Disjoint J {hi i} := by
          simpa [tests] using agree J hJ (i, 2) ⟨hI, Set.mem_univ _⟩
        exact singleton_cell_agrees hEnd hx hyJ hyW eq'
    · have hStart : J ⊆ {lo i} ∨ Disjoint J {lo i} := by
        simpa [tests] using agree J hJ (i, 1) ⟨hI, Set.mem_univ _⟩
      exact singleton_cell_agrees hStart hx hyJ hyW eq.symm
  · exact Or.inr (Set.disjoint_left.mpr fun x hx hx' => meet ⟨x, hx, hx'⟩)

end Lax610153Proofs
