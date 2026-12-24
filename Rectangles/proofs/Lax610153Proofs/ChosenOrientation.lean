import Lax610153.Strips
import Lax610153Proofs.PathReverse
import Lax610153Proofs.ProjectWalks

namespace Lax610153Proofs
open Lax610153.Paths Lax610153.Orientation Lax610153.TimeRanges Lax610153.Walks
open Lax610153.Strips

private theorem spelling_congr {n : ℕ} {a b : ℕ → Tick}
    (eq : ∀ i ≤ n, sameCopy (a i) (b i)) : spelling n a = spelling n b := by
  funext i
  have same := eq i.val (Nat.le_of_lt_succ i.isLt)
  exact Prod.ext same.1 same.2

/-- Equal panel and copy-index sequences give the same orientation decision. -/
theorem chosen_congr {n : ℕ} {a b : ℕ → Tick}
    (eq : ∀ i ≤ n, sameCopy (a i) (b i)) : chosen n a ↔ chosen n b := by
  have reversed (i : ℕ) (_ : i ≤ n) : sameCopy (flipPath n a i) (flipPath n b i) := by
    have same := eq (n - i) (Nat.sub_le n i)
    exact ⟨same.1, congrArg Bool.not same.2⟩
  unfold chosen
  rw [spelling_congr eq, spelling_congr reversed]

/-- Every complete path has a selected orientation under the spelling order. -/
theorem choose_orientation {P : Lax610153.Walks.System} (p : Paired P)
    (sep : ∀ x y, P x y → ¬ sameCopy x y) {n : ℕ} {a : ℕ → Tick}
    (c : complete P n a) : chosen n a ∨ chosen n (flipPath n a) := by
  have distinct := word_distinct sep (reverse_complete p c)
  rw [reverse_twice] at distinct
  rcases trichotomous_of WellOrderingRel (spelling n (flipPath n a)) (spelling n a) with
    lt | eq | gt
  · right
    unfold chosen
    rwa [reverse_twice]
  · exact (distinct eq).elim
  · exact Or.inl gt

/-- A path with the spelling of the opposite direction cannot also be chosen. -/
theorem opposite_orientation {n : ℕ} {a b : ℕ → Tick} (ca : chosen n a)
    (eq : ∀ i ≤ n, sameCopy (flipPath n a i) (b i)) : ¬ chosen n b := by
  intro cb
  have opposite := (chosen_congr eq).mpr cb
  unfold chosen at ca opposite
  rw [reverse_twice] at opposite
  exact asymm ca opposite

end Lax610153Proofs
