import Lax610153Proofs.ActiveScores
import Lax610153Proofs.MixedAvailability
import Lax610153.WindowTests

namespace Lax610153Proofs
open Lax610153.Copies Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation
open Lax610153.Availability Lax610153.WindowTests
open scoped Classical

variable {m b : ℕ} {F E Common : Lax610153.Walks.System} {U : Systems m}
variable {X : ListOfWalks m} {p : Scores m} {w : Tick → Fin m}

/-- The pre-deletion system satisfies the availability invariant on traces
with sufficiently few fresh steps. The premise on old availability refers to
journeys in the transported pairing. -/
theorem active_invariant (hb : 0 < b) (bound : invariant b X) (mf : PartialMatching F)
    (lengths : Lengths F U X p w) (pair : Paired Common)
    (pre : ∀ v, Paired (moved F (U v)))
    (sub : ∀ v x y, prior F E U w v x y → Common x y)
    (dis : ∀ x y z, F x y → (E y z ∨ E z y) → False)
    (all : ∀ v k x y, 0 < k → journey (moved F (U v)) k x y → ∃ u, F u x ∧ X v u k) :
    invariant b (fun v x n => ∃ a, a 0 = x ∧ follows (prior F E U w v) n a ∧
      ((Finset.range n).filter (newAt E a)).card < b) := by
  have excluded : excludes E w (prior F E U w) := by
    intro v x y edge fresh
    rcases edge with previous | forward | reverse
    · obtain ⟨u, _, transfer, _, _⟩ := previous
      exact (dis u x y transfer fresh).elim
    · exact forward.2
    · exact ⟨reverse.2.2, reverse.2.1⟩
  intro x n W ne present
  apply admitted_invariant hb bound mf lengths pair.matching sub excluded x n W ne
  intro v hv
  obtain ⟨a, origin, go, few⟩ := present v hv
  have oldOrFresh : ∀ x y, prior F E U w v x y → moved F (U v) x y ∨ E x y ∨ E y x := by
    intro x y edge
    rcases edge with previous | forward | reverse
    · exact Or.inl previous
    · exact Or.inr (Or.inl forward.1)
    · exact Or.inr (Or.inr reverse.1)
  exact ⟨a, origin, go, active_tests (pre v) lengths (all v) oldOrFresh go few⟩

end Lax610153Proofs
