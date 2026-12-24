import Lax610153.Paths
import Lax610153Proofs.ProjectWalks

namespace Lax610153Proofs
open Lax610153.Paths Lax610153.Orientation Lax610153.TimeRanges Lax610153.Walks

theorem complete_through {P : Lax610153.Walks.System} {k : ℕ} (p : Paired P)
    (short : ∀ n a, follows P n a → n ≤ k) (x : Tick) :
    ∃ n a, complete P n a ∧ ∃ i ≤ n, a i = x := by
  let lengths : Set ℕ := {n | ∃ a, follows P n a ∧ ∃ i ≤ n, a i = x}
  have finite : lengths.Finite := (Set.finite_Iic k).subset (fun n ⟨a, ha, _⟩ => short n a ha)
  have initial : lengths.Nonempty := by
    have followsZero : follows P 0 (fun _ => x) := fun j hj => (Nat.not_lt_zero j hj).elim
    exact ⟨0, (fun _ => x), followsZero, 0, le_rfl, rfl⟩
  obtain ⟨n, ⟨a, ha, i, hi, atX⟩, maximal⟩ := lengths.exists_max_image id finite initial
  have first : stop P (other (a 0)) := by
    intro y paired
    let prefixed : ℕ → Tick
      | 0 => y
      | j + 1 => a j
    have followsLonger : follows P (n + 1) prefixed := by
      intro j hj
      cases j with
      | zero => exact p.reverse _ _ paired
      | succ j => exact ha j (by omega)
    have longer : n + 1 ∈ lengths :=
      ⟨prefixed, followsLonger, i + 1, Nat.succ_le_succ hi, atX⟩
    exact Nat.not_succ_le_self n (maximal (n + 1) longer)
  have last : stop P (a n) := by
    intro y paired
    let appended (j : ℕ) := if j ≤ n then a j else other y
    have followsLonger : follows P (n + 1) appended := by
      intro j hj
      by_cases earlier : j < n
      · have next : j + 1 ≤ n := by omega
        simpa only [appended, if_pos earlier.le, if_pos next] using ha j earlier
      · have eq : j = n := by omega
        subst j
        have next : ¬n + 1 ≤ n := by omega
        change P (appended n) (other (appended (n + 1)))
        simpa only [appended, if_pos le_rfl, if_neg next, other_other] using paired
    have longer : n + 1 ∈ lengths := ⟨appended, followsLonger, i, hi.trans (Nat.le_succ n), by
      simpa only [appended, if_pos hi] using atX⟩
    exact Nat.not_succ_le_self n (maximal (n + 1) longer)
  exact ⟨n, a, ⟨ha, first, last⟩, i, hi, atX⟩

end Lax610153Proofs
