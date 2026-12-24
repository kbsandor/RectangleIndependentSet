import Lax610153Proofs.ReachLinks
import Lax610153Proofs.LoopErase

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.LinkChains

/-- The start of a simple chain lies only on its first link. -/
theorem simple_start {l : ℕ} {x : ℕ → Point} (a : simpleChain l x)
    (i : ℕ) (hi : i < l) (hit : x 0 ∈ Set.uIcc (x i) (x (i+1))) : i = 0 := by
  by_contra nonzero
  have positive : 0 < i := Nat.pos_of_ne_zero nonzero
  obtain ⟨first, eq⟩ := a.2 0 i positive hi (x 0) Set.left_mem_uIcc hit
  exact a.1 0 (positive.trans hi) (eq.trans (congrArg x first))

/-- The end of a simple chain lies only on its last link. -/
theorem simple_end {l : ℕ} {x : ℕ → Point} (a : simpleChain l x)
    (i : ℕ) (hi : i < l) (hit : x l ∈ Set.uIcc (x i) (x (i+1))) : i+1 = l := by
  by_contra earlier
  have lastEnd : l-1+1 = l := by omega
  have lastHit : x l ∈ Set.uIcc (x (l-1)) (x (l-1+1)) := by
    rw [lastEnd]
    exact Set.right_mem_uIcc
  obtain ⟨_, eq⟩ := a.2 i (l-1) (by omega) (by omega) (x l) hit lastHit
  exact a.1 (l-1) (by omega) (eq.symm.trans (congrArg x lastEnd).symm)

/-- Two simple chains concatenate to a simple chain if their traces meet
only at the shared endpoint. This includes either empty chain. -/
theorem simple_join {k l : ℕ} {x y : ℕ → Point}
    (joint : x k = y 0) (a : simpleChain k x) (b : simpleChain l y)
    (only : ∀ z ∈ trace k x, z ∈ trace l y → z = x k) :
    simpleChain (k+l) (joinChain k x y) := by
  constructor
  · intro i hi
    by_cases before : i < k
    · rw [join_chain_left before.le, join_chain_left (by omega : i+1 ≤ k)]
      exact a.1 i before
    · have after : k ≤ i := le_of_not_gt before
      rw [join_chain_right joint after, join_chain_right joint (by omega : k ≤ i+1),
        show i+1-k = i-k+1 by omega]
      exact b.1 (i-k) (by omega)
  · intro i j ij hj p hp hq
    by_cases jLeft : j < k
    · have iLeft : i < k := ij.trans jLeft
      rw [join_chain_left iLeft.le, join_chain_left (by omega : i+1 ≤ k)] at hp
      rw [join_chain_left jLeft.le, join_chain_left (by omega : j+1 ≤ k)] at hq
      obtain ⟨neighbor, atJoint⟩ := a.2 i j ij jLeft p hp hq
      exact ⟨neighbor, atJoint.trans (join_chain_left jLeft.le).symm⟩
    · have jRight : k ≤ j := le_of_not_gt jLeft
      rw [join_chain_right joint jRight, join_chain_right joint (by omega : k ≤ j+1),
        show j+1-k = j-k+1 by omega] at hq
      by_cases iLeft : i < k
      · rw [join_chain_left iLeft.le, join_chain_left (by omega : i+1 ≤ k)] at hp
        have pJoint : p = x k := only p ⟨i,iLeft,hp⟩ ⟨j-k,by omega,hq⟩
        have leftEnd : i+1 = k := simple_end a i iLeft (pJoint ▸ hp)
        have yHit : y 0 ∈ Set.uIcc (y (j-k)) (y (j-k+1)) := (pJoint.trans joint) ▸ hq
        have rightStart : j-k = 0 := simple_start b (j-k) (by omega) yHit
        have jEq : j = k := by omega
        exact ⟨jEq.trans leftEnd.symm, pJoint.trans
          ((congrArg x jEq).symm.trans (join_chain_left jEq.le).symm)⟩
      · have iRight : k ≤ i := le_of_not_gt iLeft
        rw [join_chain_right joint iRight, join_chain_right joint (by omega : k ≤ i+1),
          show i+1-k = i-k+1 by omega] at hp
        obtain ⟨neighbor, atJoint⟩ := b.2 (i-k) (j-k) (by omega) (by omega) p hp hq
        exact ⟨by omega, atJoint.trans (join_chain_right joint jRight).symm⟩

end Lax610153Proofs
