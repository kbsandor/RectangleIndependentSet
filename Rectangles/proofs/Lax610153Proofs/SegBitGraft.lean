import Lax610153Proofs.TreeGraft
import Mathlib.Tactic.Ring

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.Regions Lax610153.Spines Lax610153.SegmentTrees
open Lax610153.Ranking

private theorem finite_group_leaves {G : ℕ} {P : Region} {H : Set Region}
    (tree : RegionTree G P H) : H.Finite := by
  induction tree with
  | leaf P _ _ => exact Set.finite_singleton P
  | split P children branches _ _ _ _ _ _ ih =>
    exact children.finite_toSet.biUnion ih

/-- Attach the local trees to the existing group leaves, retaining
coverage of each selected segment and the predicate at every final leaf. -/
theorem refine_group_tree {ι : Type} {H : Set Region} {V : Finset ι} {G : ℕ}
    {B : Box ℝ} {S : ι → Segment} {good : Region → Prop}
    (tree : RegionTree G (boxSet B) H)
    (located : ∀ i ∈ V, ∃ P ∈ H, points (S i) ⊆ interior P)
    (below : ∀ P ∈ H, ∃ U : Set Region, RegionTree G P U ∧
      (∀ i ∈ V, points (S i) ⊆ interior P → ∃ R ∈ U, points (S i) ⊆ interior R) ∧
      ∀ R ∈ U, good R) :
    ∃ U : Set Region, RegionTree G (boxSet B) U ∧ U.Finite ∧
      (∀ i ∈ V, ∃ R ∈ U, points (S i) ⊆ interior R) ∧ ∀ R ∈ U, good R := by
  classical
  choose! U localTree inside admissible using below
  have grafted := tree_graft tree U localTree
  refine ⟨⋃ P ∈ H, U P,grafted,finite_group_leaves grafted,?_,?_⟩
  · intro i hi
    obtain ⟨P,hP,hInside⟩ := located i hi
    obtain ⟨R,hR,hPoints⟩ := inside P hP i hi hInside
    exact ⟨R,Set.mem_iUnion₂.mpr ⟨P,hP,hR⟩,hPoints⟩
  · intro R hR
    obtain ⟨P,hP,hR⟩ := Set.mem_iUnion₂.mp hR
    exact admissible P hP R hR

/-- Bound the clipped tree cost by the budget used in the rim argument. -/
theorem clip_tree_price {p k G : ℕ} (hk : 1 ≤ k) (room : 8*k^2 ≤ G)
    (small : p ≤ 10*G) :
    (192*k^2+2)*(2*(p+192*k^2)^2) ≤ 10^100*G^8 := by
  have square : 1 ≤ k^2 := Nat.succ_le_of_lt (pow_pos (show 0 < k from hk) 2)
  have g : 8 ≤ G := by omega
  have rows : 192*k^2 ≤ 24*G := by
    simpa only [← Nat.mul_assoc] using Nat.mul_le_mul_left 24 room
  have first : 192*k^2+2 ≤ 25*G := by omega
  have second : p+192*k^2 ≤ 34*G := by omega
  calc
    _ ≤ (25*G)*(2*(34*G)^2) := by
      exact Nat.mul_le_mul first (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left second 2))
    _ = 57800*G^3 := by ring
    _ ≤ 10^100*G^8 :=
      Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (by omega) (by decide))

end Lax610153Proofs
