import Lax610153Proofs.StackTransfers
import Lax610153Proofs.StackScan

namespace Lax610153Proofs

open Lax610153.BitTree Lax610153.BitStacks

theorem stack_bits_length (x : T) : (bits x).length = size x := by
  induction x with
  | z => rfl
  | p a b ihA ihB =>
    simp only [bits, size, List.length_cons, List.length_append, ihA, ihB]
    omega

theorem stack_drop (x : T) (tail : List Bool) :
    ∃ u ≤ 9*size x+3, Runs dropTree (initial (bits x ++ tail)) (initial tail) u := by
  obtain ⟨cost, bound, run⟩ := stack_scan_left x tail [] []
  simp only [List.append_nil] at run
  have finish : Runs (clear .left) (mkStackConfig tail (bits x).reverse [] []) (initial tail)
      (2*size x+1) := by
    simpa [initial, stack_bits_length] using
      (stack_clear .left (bits x).reverse (mkStackConfig tail (bits x).reverse [] []) rfl)
  exact ⟨_, by omega, .seq run finish⟩

theorem stack_swap (x y : T) (tail : List Bool) :
    ∃ u ≤ 11*(size x+size y)+6,
      Runs swapTrees (initial (bits x ++ (bits y ++ tail))) (initial (bits y ++ (bits x ++ tail))) u := by
  obtain ⟨costX, boundX, runX⟩ := stack_scan_left x (bits y ++ tail) [] []
  obtain ⟨costY, boundY, runY⟩ := stack_scan_right y tail (bits x).reverse []
  simp only [List.append_nil] at runX runY
  have backX : Runs (flipStack .left .main) (mkStackConfig tail (bits x).reverse (bits y).reverse [])
      (mkStackConfig (bits x ++ tail) [] (bits y).reverse []) (4*size x+1) := by
    simpa [mkStackConfig, stack_bits_length] using
      (stack_flip .left .main (by decide) (bits x).reverse
        (mkStackConfig tail (bits x).reverse (bits y).reverse []) rfl)
  have backY : Runs (flipStack .right .main) (mkStackConfig (bits x ++ tail) [] (bits y).reverse [])
      (initial (bits y ++ (bits x ++ tail))) (4*size y+1) := by
    simpa [mkStackConfig, initial, stack_bits_length] using
      (stack_flip .right .main (by decide) (bits y).reverse
        (mkStackConfig (bits x ++ tail) [] (bits y).reverse []) rfl)
  exact ⟨_, by omega, .seq runX (.seq runY (.seq backX backY))⟩

theorem stack_copy (x : T) (tail : List Bool) :
    ∃ u ≤ 20*size x+5,
      Runs copyTree (initial (bits x ++ tail)) (initial (bits x ++ (bits x ++ tail))) u := by
  obtain ⟨cost, bound, run⟩ := stack_scan_left x tail [] []
  simp only [List.append_nil] at run
  have dup : Runs dupReverse (mkStackConfig tail (bits x).reverse [] [])
      (mkStackConfig (bits x ++ tail) [] (bits x) []) (5*size x+1) := by
    simpa [stack_bits_length] using stack_dup_reverse (bits x).reverse tail [] []
  have reverseCopy : Runs (flipStack .right .left) (mkStackConfig (bits x ++ tail) [] (bits x) [])
      (mkStackConfig (bits x ++ tail) (bits x).reverse [] []) (4*size x+1) := by
    simpa [mkStackConfig, stack_bits_length] using
      (stack_flip .right .left (by decide) (bits x) (mkStackConfig (bits x ++ tail) [] (bits x) []) rfl)
  have addCopy : Runs (flipStack .left .main) (mkStackConfig (bits x ++ tail) (bits x).reverse [] [])
      (initial (bits x ++ (bits x ++ tail))) (4*size x+1) := by
    simpa [mkStackConfig, initial, stack_bits_length] using
      (stack_flip .left .main (by decide) (bits x).reverse
        (mkStackConfig (bits x ++ tail) (bits x).reverse [] []) rfl)
  exact ⟨_, by omega, .seq run (.seq dup (.seq reverseCopy addCopy))⟩

end Lax610153Proofs
