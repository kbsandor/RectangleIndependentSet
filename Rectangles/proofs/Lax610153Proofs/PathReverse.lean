import Lax610153.Paths
import Lax610153Proofs.ProjectWalks

namespace Lax610153Proofs
open Lax610153.Paths Lax610153.Orientation Lax610153.TimeRanges Lax610153.Walks

variable {P : Lax610153.Walks.System} {n : ℕ} {a : ℕ → Tick}

/-- Reverse the edges and exchange the two terminal stop conditions. -/
theorem reverse_complete (p : Paired P) (c : complete P n a) : complete P n (flipPath n a) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have k : n - (i + 1) < n := by omega
    have next : n - (i + 1) + 1 = n - i := by omega
    have edge := c.1 _ k
    rw [next] at edge
    change P (other (a (n - i))) (other (other (a (n - (i + 1)))))
    rw [other_other]
    exact p.reverse _ _ edge
  · simpa only [flipPath, Nat.sub_zero, other_other] using c.2.2
  · simpa only [flipPath, Nat.sub_self] using c.2.1

/-- Equal forward and reverse spellings would identify the two copies
of the middle position, or would give a middle edge on one copy. -/
theorem word_distinct (sep : ∀ x y, P x y → ¬ sameCopy x y) (c : complete P n a) :
    spelling n a ≠ spelling n (flipPath n a) := by
  intro eq
  let k := n / 2
  have parity : n = 2 * k ∨ n = 2 * k + 1 := by
    dsimp [k]
    omega
  have kn : k < n + 1 := by omega
  have spelled := congrFun eq ⟨k, kn⟩
  rcases parity with even | odd
  · have middle : n - k = k := by omega
    have bit : (a k).2 = !(a k).2 := by
      simpa only [spelling, flipPath, other, middle] using congrArg Prod.snd spelled
    cases hb : (a k).2 <;> simp [hb] at bit
  · have middle : n - k = k + 1 := by omega
    have edge : P (a k) (other (a (k + 1))) := c.1 k (by omega)
    have copy : sameCopy (a k) (other (a (k + 1))) := by
      exact ⟨by simpa only [spelling, flipPath, middle] using congrArg Prod.fst spelled,
        by simpa only [spelling, flipPath, middle] using congrArg Prod.snd spelled⟩
    exact sep _ _ edge copy

/-- Reversing twice restores all letters, which are indexed only up to the endpoint. -/
theorem reverse_twice (n : ℕ) (a : ℕ → Tick) :
    spelling n (flipPath n (flipPath n a)) = spelling n a := by
  funext i
  have twice : n - (n - i.val) = i.val := by
    have := i.isLt
    omega
  simp only [spelling, flipPath, twice, other_other]

end Lax610153Proofs
