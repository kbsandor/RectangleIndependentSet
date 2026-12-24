import Lax610153.Orientation

namespace Lax610153Proofs
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation

private theorem reverse_before (d : Bool) (x y : ℝ) :
    before (!d) y x ↔ before d x y := by
  cases d <;> rfl

private theorem copy_sense (s : Set Cell → Bool → Bool) {a b : Tick}
    (h : sameCopy a b) : s a.1.1 a.2 = s b.1.1 b.2 := by
  rw [h.1, h.2]

private theorem oriented_walk {P : Lax610153.Walks.System} (s : Set Cell → Bool → Bool)
    (swap : ∀ C b, s C (!b) = !(s C b))
    (edge : ∀ a b c d, P a b → P c d → sameCopy a c → sameCopy b d →
      (before (s a.1.1 a.2) a.1.2 c.1.2 ↔ before (s b.1.1 b.2) d.1.2 b.1.2))
    (n : ℕ) (a b : ℕ → Tick) :
    follows P n a → follows P n b → (∀ i ≤ n, sameCopy (a i) (b i)) →
      (before (s (a 0).1.1 (a 0).2) (a 0).1.2 (b 0).1.2 ↔
        before (s (a n).1.1 (a n).2) (a n).1.2 (b n).1.2) := by
  induction n with
  | zero =>
    intro _ _ _
    rfl
  | succ n ih =>
    intro ha hb agree
    have earlier := ih (fun i hi => ha i (hi.trans (Nat.lt_succ_self n)))
      (fun i hi => hb i (hi.trans (Nat.lt_succ_self n)))
      (fun i hi => agree i (hi.trans (Nat.le_succ n)))
    have next := agree (n + 1) le_rfl
    have arriving : sameCopy (other (a (n + 1))) (other (b (n + 1))) :=
      ⟨next.1, congrArg Bool.not next.2⟩
    have step := edge _ _ _ _ (ha n (Nat.lt_succ_self n)) (hb n (Nat.lt_succ_self n))
      (agree n (Nat.le_succ n)) arriving
    change before (s (a n).1.1 (a n).2) (a n).1.2 (b n).1.2 ↔
      before (s (a (n + 1)).1.1 (!(a (n + 1)).2)) (b (n + 1)).1.2 (a (n + 1)).1.2 at step
    rw [swap, reverse_before] at step
    exact earlier.trans step

/-- A return to the original outgoing copy preserves the physical time order. -/
theorem return_order {P : Lax610153.Walks.System} (s : Set Cell → Bool → Bool)
    (swap : ∀ C b, s C (!b) = !(s C b))
    (edge : ∀ a b c d, P a b → P c d → sameCopy a c → sameCopy b d →
      (before (s a.1.1 a.2) a.1.2 c.1.2 ↔ before (s b.1.1 b.2) d.1.2 b.1.2)) :
    increasingReturns P := by
  intro n a b ha hb agree ret
  have ends := copy_sense s ret
  cases dir : s (a 0).1.1 (a 0).2
  · have ordered := oriented_walk s swap edge n b a hb ha fun i hi =>
      ⟨(agree i hi).1.symm, (agree i hi).2.symm⟩
    rw [← copy_sense s (agree 0 (Nat.zero_le n)), ← copy_sense s (agree n le_rfl), ← ends, dir]
      at ordered
    exact ordered
  · have ordered := oriented_walk s swap edge n a b ha hb agree
    rw [← ends, dir] at ordered
    exact ordered

end Lax610153Proofs
