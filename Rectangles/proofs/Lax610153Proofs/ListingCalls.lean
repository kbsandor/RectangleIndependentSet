import Lax610153.SearchCounts
import Lax610153Proofs.CodeGrowth

namespace Lax610153Proofs

open Lax610153.Ranking Lax610153.GridDescriptions Lax610153.SearchCounts

private theorem code_tree_output (n j : ℕ) : (codeTree n j).1 = codes n j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [codeTree, codes, ih]

private theorem code_tree_calls (n j : ℕ) :
    (codeTree n j).2 ≤ ((alphabet n).card + 1)^j := by
  induction j with
  | zero => simp [codeTree]
  | succ j ih =>
    let B := (alphabet n).card + 1
    have positive : 1 ≤ B^j :=
      Nat.succ_le_of_lt (pow_pos (Nat.zero_lt_succ _) _)
    change 1 + (alphabet n).card * (codeTree n j).2 ≤ B^(j+1)
    calc
      _ ≤ B^j + (alphabet n).card * B^j :=
        Nat.add_le_add positive (Nat.mul_le_mul_left _ ih)
      _ = B^(j+1) := by rw [pow_succ]; dsimp [B]; ring

/-- The source-level listing count covers both the recursive calls and
the description tests at costs zero through `W`. -/
theorem listing_calls {n : ℕ} (R : Fin n → Box ℕ) (large : 2 ≤ n) (W : ℕ) :
    (listing R W).2 ≤ 2 * n^(13*W) := by
  have cost_test (j : ℕ) : (tests R j).2 ≤ 2 * n^(12*j) := by
    change (codeTree n j).2 + (codeTree n j).1.card ≤ _
    rw [code_tree_output]
    have pow_bound : ((alphabet n).card + 1)^j ≤ n^(12*j) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (alphabet_card n large) _
    calc
      _ ≤ ((alphabet n).card + 1)^j + ((alphabet n).card + 1)^j :=
        Nat.add_le_add (code_tree_calls n j) (codes_card n j)
      _ ≤ n^(12*j) + n^(12*j) := Nat.add_le_add pow_bound pow_bound
      _ = _ := (two_mul _).symm
  have layer_count : W+1 ≤ n^W :=
    (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := W))).trans (Nat.pow_le_pow_left large _)
  change ∑ j ∈ Finset.range (W+1), (tests R j).2 ≤ _
  calc
    _ ≤ ∑ _j ∈ Finset.range (W+1), 2 * n^(12*W) := by
      apply Finset.sum_le_sum
      intro j hj
      have h := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      exact (cost_test j).trans (Nat.mul_le_mul_left 2
        (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 12 h)))
    _ = (W+1) * (2 * n^(12*W)) := by simp
    _ ≤ n^W * (2 * n^(12*W)) := Nat.mul_le_mul_right _ layer_count
    _ = 2 * n^(13*W) := by rw [show 13*W = W + 12*W by omega, pow_add]; ring

end Lax610153Proofs
