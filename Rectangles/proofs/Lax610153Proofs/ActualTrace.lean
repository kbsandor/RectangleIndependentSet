import Lax610153.Availability
import Lax610153Proofs.ProjectWalks

namespace Lax610153Proofs
open Lax610153.Copies Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation

/-- A starting copy determines every subsequent position of an actual trace. -/
theorem actual_trace {P : Lax610153.Walks.System} {n : ℕ} {a b : ℕ → Tick}
    (h : PartialMatching P) (ha : follows P n a) (hb : follows P n b) (e : a 0 = b 0) :
    ∀ i ≤ n, a i = b i := by
  intro i
  induction i with
  | zero => exact fun _ => e
  | succ i ih =>
    intro within
    have lt : i < n := within
    have sameStart := ih lt.le
    have stepB : P (a i) (other (b (i + 1))) := sameStart.symm ▸ hb i lt
    exact other_injective (h.1 _ _ _ (ha i lt) stepB)

/-- The endpoint relation records every indexed trace of the given length. -/
theorem follows_journey {P : Lax610153.Walks.System} {n : ℕ} {a : ℕ → Tick}
    (ha : follows P n a) : journey P n (a 0) (a n) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have rest : follows P n (fun i => a (i + 1)) := by
      intro i lt
      exact ha (i + 1) (Nat.succ_lt_succ lt)
    exact ⟨a 1, ha 0 (Nat.succ_pos n), ih rest⟩

end Lax610153Proofs
