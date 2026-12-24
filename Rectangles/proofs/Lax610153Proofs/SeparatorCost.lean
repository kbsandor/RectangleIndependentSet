import Lax610153.SeparatorTree
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic

namespace Lax610153Proofs

open Lax610153.SeparatorTree

private noncomputable def potential (r v : ℕ) : ℝ :=
  if v ≤ r then 0 else 6 * (v : ℝ) - 5 * √(r : ℝ) * √(v : ℝ)

private theorem child_bound {r v w : ℕ} (large : r < v) (balanced : 3*w ≤ 2*v) :
    √(v : ℝ) * potential r w ≤ (6 * √(v : ℝ) - 6 * √(r : ℝ)) * (w : ℝ) := by
  have roots : √(r : ℝ) ≤ √(v : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast large.le)
  by_cases small : w ≤ r
  · rw [potential,if_pos small,mul_zero]
    exact mul_nonneg (by linarith) (by positivity)
  · rw [potential,if_neg small]
    have bal : 3*(w : ℝ) ≤ 2*(v : ℝ) := by exact_mod_cast balanced
    have sqw : √(w : ℝ) ^ 2 = (w : ℝ) := Real.sq_sqrt (by positivity)
    have sqv : √(v : ℝ) ^ 2 = (v : ℝ) := Real.sq_sqrt (by positivity)
    have rootBalance : 6*√(w : ℝ) ≤ 5*√(v : ℝ) := by
      have sq : (6*√(w : ℝ)) ^ 2 ≤ (5*√(v : ℝ)) ^ 2 := by
        nlinarith only [sqw,sqv,bal,show (0 : ℝ) ≤ v by positivity]
      exact le_of_sq_le_sq sq (by positivity)
    have project : 6*(w : ℝ) ≤ 5*√(v : ℝ)*√(w : ℝ) := by
      have h := mul_le_mul_of_nonneg_right rootBalance (Real.sqrt_nonneg w)
      nlinarith only [h,sqw]
    have scaled := mul_le_mul_of_nonneg_left project (Real.sqrt_nonneg r)
    linarith only [scaled]

private theorem split_bound {r v : ℕ} (large : r < v)
    (children : List (ℕ × ℕ)) (balance : ∀ p ∈ children, 3*p.1 ≤ 2*v)
    (mass : (children.map Prod.fst).sum ≤ v) :
    √(r : ℝ) * √(v : ℝ) + (children.map (fun p => potential r p.1)).sum ≤ potential r v := by
  let root := √(v : ℝ)
  let coefficient := 6*root - 6*√(r : ℝ)
  have positive : 0 < root := Real.sqrt_pos_of_pos (by exact_mod_cast (Nat.zero_le r).trans_lt large)
  have coeffNonneg : 0 ≤ coefficient := by
    have le := Real.sqrt_le_sqrt (show (r : ℝ) ≤ v by exact_mod_cast large.le)
    dsimp only [coefficient,root]
    linarith
  have mass' : (children.map (fun p => (p.1 : ℝ))).sum ≤ (v : ℝ) := by
    have castMass : ((children.map Prod.fst).sum : ℝ) ≤ (v : ℝ) := by exact_mod_cast mass
    rw [Nat.cast_list_sum,List.map_map] at castMass
    exact castMass
  have sum : root * (children.map (fun p => potential r p.1)).sum ≤ coefficient * (v : ℝ) := calc
    _ ≤ coefficient * (children.map (fun p => (p.1 : ℝ))).sum := by
      rw [← List.sum_map_mul_left, ← List.sum_map_mul_left]
      exact List.sum_le_sum (fun p hp => child_bound large (balance p hp))
    _ ≤ _ := mul_le_mul_of_nonneg_left mass' coeffNonneg
  apply le_of_mul_le_mul_left _ positive
  rw [potential,if_neg large.not_ge]
  have square : root * √(v : ℝ) = (v : ℝ) := by
    dsimp only [root]
    rw [← sq, Real.sq_sqrt (by positivity)]
  calc
    root * (√(r : ℝ) * √(v : ℝ) + (children.map (fun p => potential r p.1)).sum)
        = √(r : ℝ) * (v : ℝ) + root * (children.map (fun p => potential r p.1)).sum := by
      rw [mul_add, mul_left_comm root, square]
    _ ≤ √(r : ℝ) * (v : ℝ) + coefficient * (v : ℝ) := add_le_add (le_refl _) sum
    _ = root * (6 * (v : ℝ) - 5 * √(r : ℝ) * √(v : ℝ)) := by
      dsimp only [coefficient]
      nlinarith only [congrArg (fun x => (5 * √(r : ℝ)) * x) square]

private theorem recursion_potential {r z d : ℕ} {C : ℝ} (nonneg : 0 ≤ C)
    (tree : Recursion r C z d) : √(r : ℝ) * (d : ℝ) ≤ C * potential r z := by
  induction tree with
  | small atMost => simp [potential,atMost]
  | @split v d children large localCost balance mass next bounds =>
    have localScaled := mul_le_mul_of_nonneg_left localCost (Real.sqrt_nonneg r)
    have sum : √(r : ℝ) * ((children.map Prod.snd).sum : ℝ) ≤
        C * (children.map (fun p => potential r p.1)).sum := by
      rw [Nat.cast_list_sum, List.map_map, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
      exact List.sum_le_sum (fun p hp => bounds p hp)
    have step := mul_le_mul_of_nonneg_left (split_bound large children balance mass) nonneg
    rw [Nat.cast_add]
    nlinarith only [localScaled,sum,step]

/-- A balanced separator recursion removes at most six times the separator
constant times the initial size divided by the square root of the cutoff. -/
theorem separator_cost {r z d : ℕ} {C : ℝ} (cutoff : 1 ≤ r) (nonneg : 0 ≤ C)
    (tree : Recursion r C z d) : (d : ℝ) ≤ 6*C*(z : ℝ)/√(r : ℝ) := by
  have positive : 0 < √(r : ℝ) := Real.sqrt_pos_of_pos (by exact_mod_cast cutoff)
  have bound : potential r z ≤ 6*(z : ℝ) := by
    unfold potential
    split
    · positivity
    · have h : 0 ≤ 5 * √(r : ℝ) * √(z : ℝ) := by positivity
      linarith
  apply (le_div_iff₀ positive).mpr
  rw [mul_comm (d : ℝ)]
  calc
    _ ≤ C * potential r z := recursion_potential nonneg tree
    _ ≤ C * (6*(z : ℝ)) := mul_le_mul_of_nonneg_left bound nonneg
    _ = _ := by ring

end Lax610153Proofs
