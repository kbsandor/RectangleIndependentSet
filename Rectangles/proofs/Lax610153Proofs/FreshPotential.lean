import Lax610153.Definitions
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Union

namespace Lax610153Proofs
open Lax610153.Definitions
open scoped BigOperators

/-- Sum the loss bounds of dissection children. The parent pays from
its current fresh set, and the children pay from disjoint subsets of
the remaining fresh set. Retained indices are counted once. -/
theorem fresh_potential {n : ℕ} {α : Type} (J : Finset α)
    (Y Z G : α → Family n) (X H U D : Family n) (w g : Fin n → ℚ)
    (nw : ∀ i, 0 ≤ w i) (ng : ∀ i, 0 ≤ g i)
    (survive : X \ (U \ D) ⊆ J.biUnion Y)
    (drop : ∑ i ∈ U \ D, w i ≤ ∑ i ∈ U, g i)
    (inside : ∀ j ∈ J, G j ⊆ H \ U) (fresh : U ⊆ H)
    (once : (J : Set α).PairwiseDisjoint G)
    (apart : (J : Set α).PairwiseDisjoint Z)
    (bound : ∀ j ∈ J, (∑ i ∈ Y j, w i) ≤ (∑ i ∈ Z j, w i) + ∑ i ∈ G j, g i) :
    (∑ i ∈ X, w i) ≤ (∑ i ∈ J.biUnion Z, w i) + ∑ i ∈ H, g i := by
  let weight (S : Family n) := ∑ i ∈ S, w i
  let charge (S : Family n) := ∑ i ∈ S, g i
  have weightMono : Monotone weight := fun _ _ incl =>
    Finset.sum_le_sum_of_subset_of_nonneg incl (fun i _ _ => nw i)
  have chargeMono : Monotone charge := fun _ _ incl =>
    Finset.sum_le_sum_of_subset_of_nonneg incl (fun i _ _ => ng i)
  have unionWeight {A B : Family n} : weight (A ∪ B) ≤ weight A + weight B := by
    have count : weight (A ∪ B) + weight (A ∩ B) = weight A + weight B :=
      Finset.sum_union_inter (f := w)
    have nonnegative : 0 ≤ weight (A ∩ B) := Finset.sum_nonneg (fun i _ => nw i)
    exact (le_add_of_nonneg_right nonnegative).trans_eq count
  have survivors : weight (X \ (U \ D)) ≤ ∑ j ∈ J, weight (Y j) := by
    refine (weightMono survive).trans ?_
    have sum := J.apply_sup_le_sum (f := weight) (s := Y) (by simp [weight])
      (fun {A B} => unionWeight (A := A) (B := B))
    rwa [Finset.sup_eq_biUnion] at sum
  have dropped : weight (X ∩ (U \ D)) ≤ charge U :=
    (weightMono Finset.inter_subset_right).trans drop
  have partition : weight (X \ (U \ D)) + weight (X ∩ (U \ D)) = weight X := by
    simpa only [Finset.sdiff_inter_self_left] using
      (Finset.sum_sdiff (f := w) (Finset.inter_subset_left : X ∩ (U \ D) ⊆ X))
  have chargeUsed : ∑ j ∈ J, charge (G j) ≤ charge (H \ U) := by
    have sum : charge (J.biUnion G) = ∑ j ∈ J, charge (G j) :=
      Finset.sum_biUnion (f := g) once
    rw [← sum]
    exact chargeMono (Finset.biUnion_subset.mpr inside)
  have chargePartition : charge (H \ U) + charge U = charge H := Finset.sum_sdiff (f := g) fresh
  have zSum : weight (J.biUnion Z) = ∑ j ∈ J, weight (Z j) := Finset.sum_biUnion (f := w) apart
  have indexed : (∑ j ∈ J, weight (Y j)) ≤ weight (J.biUnion Z) + ∑ j ∈ J, charge (G j) := by
    have comparison :
        (∑ j ∈ J, weight (Y j)) ≤ ∑ j ∈ J, (weight (Z j) + charge (G j)) :=
      Finset.sum_le_sum bound
    have distribute :
        (∑ j ∈ J, (weight (Z j) + charge (G j))) =
          (∑ j ∈ J, weight (Z j)) + ∑ j ∈ J, charge (G j) := Finset.sum_add_distrib
    exact (comparison.trans_eq distribute).trans_eq (congrArg (· + ∑ j ∈ J, charge (G j)) zSum.symm)
  have parent : weight X ≤ (∑ j ∈ J, weight (Y j)) + charge U :=
    partition ▸ add_le_add survivors dropped
  have combined : (∑ j ∈ J, charge (G j)) + charge U ≤ charge H :=
    (add_le_add chargeUsed le_rfl).trans_eq chargePartition
  change weight X ≤ weight (J.biUnion Z) + charge H
  refine parent.trans ((add_le_add indexed le_rfl).trans ?_)
  rw [add_assoc]
  exact add_le_add le_rfl combined

end Lax610153Proofs
