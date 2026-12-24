import Lax610153.Availability
import Lax610153Proofs.StrictGain

namespace Lax610153Proofs
open Lax610153.TimeRanges Lax610153.Walks Lax610153.Availability

variable {m b : ℕ} {X : ListOfWalks m}

theorem old_lengths (hm : 0 < m) (hb : 0 < b) (h : invariant b X)
    (F : Lax610153.Walks.System) (U : Systems m) : ∃ p winner, Lengths F U X p winner := by
  classical
  have bound {v : Fin m} {a : Tick} {n : ℕ} (hn : possible F U X v a n) : n ≤ b ^ m := by
    by_cases pos : 0 < n
    · obtain ⟨_, x, _, hx⟩ := hn n pos le_rfl
      have strict := h x n {v} ⟨v, Finset.mem_singleton_self _⟩ (by
        intro u hu
        obtain rfl := Finset.mem_singleton.mp hu
        exact hx)
      exact (strict.trans_le (Nat.pow_le_pow_right hb (Nat.sub_le _ _))).le
    · exact (Nat.eq_zero_of_not_pos pos).trans_le (Nat.zero_le _)
  have longest (v : Fin m) (a : Tick) :
      ∃ p : ℕ, ∀ n, n ≤ p ↔ possible F U X v a n := by
    let candidates : Set ℕ := {n | possible F U X v a n}
    have finite : candidates.Finite := (Set.finite_Iic (b ^ m)).subset (fun _ hn => bound hn)
    have zero : (0 : ℕ) ∈ candidates := by
      intro k pos le
      exact (Nat.lt_irrefl 0 (pos.trans_le le)).elim
    obtain ⟨p, hp, maximal⟩ := candidates.exists_max_image id finite ⟨0, zero⟩
    refine ⟨p, fun n => ⟨?_, maximal n⟩⟩
    intro np k pos kn
    exact hp k pos (kn.trans np)
  choose p exactness using longest
  have existsWinner (a : Tick) : ∃ w : Fin m, ∀ v, p v a ≤ p w a := by
    have nonempty : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    obtain ⟨w, _, best⟩ := Finset.exists_max_image Finset.univ (fun v => p v a) nonempty
    exact ⟨w, fun v => best v (Finset.mem_univ _)⟩
  choose winner best using existsWinner
  exact ⟨p, winner, exactness, fun v a => best a v⟩

end Lax610153Proofs
