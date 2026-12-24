import Lax610153Proofs.ChildComplexity

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Regions
open Lax610153.Groups Lax610153.Panels

/-- The endpoints of a finite rectangle family define a grid with at most
twice as many coordinates on each axis as there are rectangles. -/
theorem family_grid (F : Set Cell) (fin : F.Finite) (size : ∀ R ∈ F, proper R) :
    IsRegion (area F) ∧ sides (area F) ≤ 8 * F.ncard ^ 2 := by
  classical
  let := fin.fintype
  let k := Fintype.card ↥F
  let e : Fin k ≃ ↥F := (Fintype.equivFin ↥F).symm
  let R (i : Fin k) : Cell := (e i).1
  have hk : k = F.ncard := Set.fintypeCard_eq_ncard F
  have region : area F = ⋃ i, boxSet (R i) := by
    ext z
    constructor
    · intro hz
      obtain ⟨Q, hQ, hzQ⟩ := Set.mem_iUnion₂.mp hz
      exact Set.mem_iUnion.mpr ⟨e.symm ⟨Q, hQ⟩, by
        simpa only [R, Equiv.apply_symm_apply] using hzQ⟩
    · intro hz
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
      exact Set.mem_iUnion₂.mpr ⟨R i, (e i).2, hi⟩
  refine ⟨⟨k, R, fun i => size (R i) (e i).2, region⟩, ?_⟩
  rw [region]
  let coords (I : Fin k → Interval ℝ) : Finset ℝ :=
    (Finset.univ.image fun i => (I i).lo) ∪ (Finset.univ.image fun i => (I i).hi)
  have bound (I : Fin k → Interval ℝ) : (coords I).card ≤ 2 * k := by
    have imageBound (u : Fin k → ℝ) : (Finset.univ.image u).card ≤ k :=
      Finset.card_image_le.trans_eq (by simp)
    exact (Finset.card_union_le _ _).trans
      ((Nat.add_le_add (imageBound fun i => (I i).lo) (imageBound fun i => (I i).hi)).trans (by omega))
  have edges (I : Fin k → Interval ℝ) (i : Fin k) :
      (I i).lo ∈ coords I ∧ (I i).hi ∈ coords I :=
    ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
  let X := coords fun i => (R i).x
  let Y := coords fun i => (R i).y
  calc
    _ ≤ X.card * Y.card * 2 := grid_bound R X Y (edges fun i => (R i).x) (edges fun i => (R i).y)
    _ ≤ (2 * k) * (2 * k) * 2 := Nat.mul_le_mul_right 2 (Nat.mul_le_mul (bound _) (bound _))
    _ = 8 * F.ncard ^ 2 := by rw [hk]; ring

end Lax610153Proofs
