import Lax610153Proofs.ActiveInsertion

namespace Lax610153Proofs
open Lax610153.Copies Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation
open Lax610153.Availability Lax610153.WindowTests
open scoped Classical

variable {m b : ℕ} {F E Common : Lax610153.Walks.System} {U : Systems m}
variable {X Z : ListOfWalks m} {p : Scores m} {w : Tick → Fin m}

/-- Intact pieces may contribute capped available traces independently of the
scores at new pairs. An intact trace uses only transferred outgoing copies.
The common matching then forces the same trace in every version containing
it. Its original start is independent of the version by transfer injectivity. -/
theorem frozen_invariant (hb : 0 < b) (bound : invariant b X) (mf : PartialMatching F)
    (lengths : Lengths F U X p w) (pair : Paired Common)
    (pre : ∀ v, Paired (moved F (U v)))
    (sub : ∀ v x y, prior F E U w v x y → Common x y)
    (dis : ∀ x y z, F x y → (E y z ∨ E z y) → False)
    (all : ∀ v k x y, 0 < k → journey (moved F (U v)) k x y → ∃ u, F u x ∧ X v u k)
    (frozen : ∀ v x n, 0 < n → Z v x n →
      ∃ a u, a 0 = x ∧ follows Common n a ∧ (∀ i < n, ∃ t, F t (a i)) ∧ F u x ∧ X v u n) :
    invariant b (fun v x n =>
      (∃ a, a 0 = x ∧ follows (prior F E U w v) n a ∧
        ((Finset.range n).filter (newAt E a)).card < b) ∨ Z v x n) := by
  let active : ListOfWalks m := fun v x n =>
    ∃ a, a 0 = x ∧ follows (prior F E U w v) n a ∧
      ((Finset.range n).filter (newAt E a)).card < b
  intro x n W ne present
  by_cases activeAll : ∀ v ∈ W, active v x n
  · exact active_invariant hb bound mf lengths pair pre sub dis all x n W ne activeAll
  by_cases zero : n = 0
  · subst n
    exact pow_pos hb _
  have pos := Nat.pos_of_ne_zero zero
  have missing : ∃ v ∈ W, ¬active v x n := by
    by_contra none
    apply activeAll
    intro v hv
    by_contra missing
    exact none ⟨v, hv, missing⟩
  obtain ⟨v, hv, inactive⟩ := missing
  obtain ⟨a, u, origin, go, transfer, ux, _⟩ :=
    frozen v x n pos ((present v hv).resolve_left inactive)
  refine bound u n W ne ?_
  intro z hz
  rcases present z hz with ⟨c, start, run, _⟩ | intact
  · have same := actual_trace pair.matching (fun i hi => sub z _ _ (run i hi)) go
      (start.trans origin.symm)
    have oldRun : follows (moved F (U z)) n c := by
      intro i hi
      have edge := run i hi
      rcases edge with old | forward | reverse
      · exact old
      · obtain ⟨t, ht⟩ := transfer i hi
        rw [← same i hi.le] at ht
        exact (dis t _ _ ht (Or.inl forward.1)).elim
      · obtain ⟨t, ht⟩ := transfer i hi
        rw [← same i hi.le] at ht
        exact (dis t _ _ ht (Or.inr reverse.1)).elim
    have journeyX : journey (moved F (U z)) n x (c n) := start ▸ follows_journey oldRun
    obtain ⟨t, tx, available⟩ := all z n x (c n) pos journeyX
    exact (mf.2 x t u tx ux) ▸ available
  · obtain ⟨_, t, _, _, _, tx, available⟩ := frozen z x n pos intact
    exact (mf.2 x t u tx ux) ▸ available

end Lax610153Proofs
