import Lax610153Proofs.WeightedTime
import Lax610153Proofs.StackCompile
import Lax610153Proofs.InterpreterSpec
import Lax610153Proofs.WeightedTheorem

namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.Computing
open Lax610153.CodeLength

open Lax610153.BinaryTime

theorem base_large (n W N : ℕ) (h : 2 ≤ W) : N+2 ≤ base n W N := by
  unfold base
  split
  · simp
  · exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))

theorem base_room (n W N : ℕ) (h : W ≤ n) : n^W ≤ base n W N := by
  rw [base,if_neg (not_lt.mpr h)]
  exact Nat.le_mul_of_pos_right _ (by omega)

theorem absorb_compile (n W N k : ℕ) (h : 2 ≤ W) :
    64 * (scans n W * base n W N ^ k) ≤ Lax610153.BinaryTime.allowance (k+6) n W N := by
  have overhead : 64 * (N+2)^k ≤ (N+2)^(k+6) := by
    rw [pow_add,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : 2 ≤ N+2) 6)
  by_cases small : n < W
  · simp only [Lax610153.BinaryTime.allowance,scans,base,small,if_true,one_mul]
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ overhead
  · simp only [Lax610153.BinaryTime.allowance,scans,base,small,if_false,one_mul,mul_pow]
    rw [Nat.mul_left_comm]
    refine Nat.mul_le_mul ?_ overhead
    rw [← pow_mul,Nat.mul_comm W k]
    exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by omega))

theorem allowance_total (n W N d : ℕ) (hd : 0 < d) (large : 2 ≤ n) :
    Lax610153.BinaryTime.allowance d n W N ≤ n ^ (d*W) * (N+2)^d := by
  unfold Lax610153.BinaryTime.allowance
  split
  · refine Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left large n).trans
      (Nat.pow_le_pow_right (by omega) ?_))
    exact le_trans (by omega : n ≤ W) (Nat.le_mul_of_pos_left W hd)
  · exact Nat.le_refl _

private def machineContext : Ctx Instance where
  base := fun i => base i.n i.budget i.length
  tape := Instance.tape
  two i := le_trans (Nat.le_add_left 2 i.length) (base_large _ _ _ (accuracy_width_ge_two _))
  fits := by
    refine ⟨4,fun i => ?_⟩
    let b := base i.n i.budget i.length
    have small : i.length + 2 ≤ b := base_large _ _ _ (accuracy_width_ge_two _)
    refine (size_input _ _ _ _).trans ?_
    change 8 * i.length ≤ b ^ 4
    rw [show (4:ℕ) = 3+1 by rfl,pow_succ]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : 2 ≤ b) 3) (by omega)

open Lax610153.WeightedAlgorithm

theorem uniform_time :
    ∃ (p : Prog) (k : ℕ), ∀ i : Instance, ∃ y,
      Rep (independentSet i.error i.touch i.boxes i.weights) y ∧
        Eval p i.tape y (scans i.n i.budget * base i.n i.budget i.length ^ k) := by
  have read : Poly machineContext (fun i : Instance =>
      (i.n,i.touch,i.error,List.ofFn (fun j => (i.boxes j,i.weights j)))) := by
    apply poly_change (poly_tape machineContext)
    intro i t h
    change i.tape = t at h
    subst t
    exact input_code _ _ _ _
  exact algorithm_time (B:=Instance.boxes) (v:=Instance.weights) read
    Instance.positive Instance.valid Instance.nonnegative (fun i h => base_room _ _ _ h)

open Lax610153.BitStacks Lax610153.Ranking Lax610153.Dissection

end Lax610153Proofs
