import Lax610153Proofs.CodeGrowth
import Lax610153Proofs.Finite

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.Ranking Lax610153.DynamicProgram Lax610153.GridDescriptions

private theorem minimum_description {n : ℕ} (R : Fin n → Box ℕ) (W : ℕ)
    {X : Family n} (hX : X ∈ states (enumerate R W)) :
    (X, cost (enumerate R W) X) ∈ atCost R (cost (enumerate R W) X) ∧
      cost (enumerate R W) X ≤ W := by
  obtain ⟨k, hk⟩ := ((mem_states (enumerate R W)).mp hX).1
  have smallest := (cost_minimum (enumerate R W) hk).1
  obtain ⟨j, hj, desc⟩ := Finset.mem_biUnion.mp smallest
  have same : cost (enumerate R W) X = j := (Finset.mem_filter.mp desc).2.2
  subst j
  exact ⟨desc, Nat.le_of_lt_succ (Finset.mem_range.mp hj)⟩

/-- Every state of cost `j` is the first projection of a description
in the cost-`j` layer. -/
theorem states_growth {n : ℕ} (R : Fin n → Box ℕ) (large : 2 ≤ n) (W j : ℕ) :
    ((states (enumerate R W)).filter (fun X => cost (enumerate R W) X = j)).card ≤
      n^(12*j) := by
  have included : (states (enumerate R W)).filter (fun X => cost (enumerate R W) X = j) ⊆
      (atCost R j).image Prod.fst := by
    intro X h
    obtain ⟨hX, eq⟩ := Finset.mem_filter.mp h
    have witness : (X,j) ∈ atCost R j := eq ▸ (minimum_description R W hX).1
    exact Finset.mem_image.mpr ⟨(X,j), witness, rfl⟩
  exact (Finset.card_le_card included).trans (Finset.card_image_le.trans (cost_growth R large j))

private theorem number_of_costs (W : ℕ) : W+1 ≤ 2^W := by
  induction W with
  | zero => decide
  | succ W ih =>
    rw [pow_succ]
    omega

/-- The enumerated states are covered by the cost layers from zero through `W`. -/
theorem all_states_growth {n : ℕ} (R : Fin n → Box ℕ) (large : 2 ≤ n) (W : ℕ) :
    (states (enumerate R W)).card ≤ n^(13*W) := by
  let layer (j : ℕ) := (states (enumerate R W)).filter (fun X => cost (enumerate R W) X = j)
  let I := Finset.range (W+1)
  have included : states (enumerate R W) ⊆ I.biUnion layer := by
    intro X hX
    have within := (minimum_description R W hX).2
    exact Finset.mem_biUnion.mpr ⟨cost (enumerate R W) X,
      Finset.mem_range.mpr (Nat.lt_succ_of_le within), Finset.mem_filter.mpr ⟨hX,rfl⟩⟩
  have layer_le (j : ℕ) (hj : j ∈ I) : (layer j).card ≤ n^(12*W) := by
    have within := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    exact (states_growth R large W j).trans
      (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 12 within))
  have range_le : W+1 ≤ n^W := (number_of_costs W).trans (Nat.pow_le_pow_left large _)
  calc
    _ ≤ (I.biUnion layer).card := Finset.card_le_card included
    _ ≤ I.card * n^(12*W) := Finset.card_biUnion_le_card_mul _ _ _ layer_le
    _ = (W+1) * n^(12*W) := by simp [I]
    _ ≤ n^W * n^(12*W) := Nat.mul_le_mul_right _ range_le
    _ = n^(13*W) := by rw [← pow_add, show W + 12*W = 13*W by omega]

end Lax610153Proofs
