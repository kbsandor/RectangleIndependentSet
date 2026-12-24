import Lax610153Proofs.RegionGrid
import Lax610153Proofs.CellQuadrant
import Mathlib.Data.Finset.Max

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.Regions Lax610153.CellGrid

/-- At a cell minimizing the sum of its two indices, the lower-left
vertex has just its upper-right quadrant occupied. -/
private theorem region_has_corner {P : Region} (reg : IsRegion P) (nonempty : P.Nonempty) :
    (corners P).Nonempty := by
  obtain ⟨f, g, W, hf, hg, rfl⟩ := region_grid reg
  obtain ⟨z, hz⟩ := nonempty
  obtain ⟨q, hq, _⟩ := Set.mem_iUnion₂.mp hz
  obtain ⟨p, hp, smallest⟩ :=
    Finset.exists_min_image W (fun p : Site => p.1 + p.2) ⟨q, hq⟩
  have upRight : incident p true true ∈ W := hp
  have upLeft : incident p false true ∉ W := by
    intro h
    have bad := smallest _ h
    change p.1 + p.2 ≤ (p.1 - 1) + p.2 at bad
    omega
  have downRight : incident p true false ∉ W := by
    intro h
    have bad := smallest _ h
    change p.1 + p.2 ≤ p.1 + (p.2 - 1) at bad
    omega
  have downLeft : incident p false false ∉ W := by
    intro h
    have bad := smallest _ h
    change p.1 + p.2 ≤ (p.1 - 1) + (p.2 - 1) at bad
    omega
  refine ⟨(node f g p, false), ?_⟩
  simp [corners, cell_quadrant hf hg, upRight, upLeft, downRight, downLeft]

/-- Each nonempty region contributes at least one corner. A finite set
of child regions can have at most one empty member. -/
theorem child_count (U : Finset Region) (reg : ∀ R ∈ U, IsRegion R) :
    U.card ≤ (∑ R ∈ U, sides R) + 1 := by
  classical
  let V := U.erase (∅ : Region)
  have total : U.card ≤ V.card + 1 := by
    by_cases empty : (∅ : Region) ∈ U
    · exact (Finset.card_erase_add_one empty).ge
    · rw [show V = U from Finset.erase_eq_of_notMem empty]
      exact Nat.le_add_right _ _
  have positive (R : Region) (hR : R ∈ V) : 1 ≤ sides R := by
    obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hR
    exact (Set.ncard_pos (corners_finite (reg R mem))).mpr
      (region_has_corner (reg R mem) (Set.nonempty_iff_ne_empty.mpr ne))
  have covered : V.card ≤ ∑ R ∈ U, sides R := by
    calc
      _ = ∑ R ∈ V, 1 := by simp
      _ ≤ ∑ R ∈ V, sides R := Finset.sum_le_sum positive
      _ ≤ ∑ R ∈ U, sides R := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.erase_subset _ _) (fun _ _ _ => Nat.zero_le _)
  exact total.trans (Nat.add_le_add_right covered 1)

end Lax610153Proofs
