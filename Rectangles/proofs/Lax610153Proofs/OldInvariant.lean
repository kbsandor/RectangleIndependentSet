import Lax610153.Availability
import Lax610153Proofs.StrictGain

namespace Lax610153Proofs
open Lax610153.Copies Lax610153.TimeRanges Lax610153.Availability

variable {m b : ℕ} {F : Lax610153.Walks.System} {U : Systems m}
variable {X : ListOfWalks m} {p : Scores m} {winner : Tick → Fin m}

/-- A common prefix length projects to one old starting copy across the selected versions. -/
theorem projected_bound (hb : 0 < b) (h : invariant b X) (f : PartialMatching F)
    (l : Lengths F U X p winner) (a : Tick) (n : ℕ) (W : Finset (Fin m))
    (ne : W.Nonempty) (all : ∀ v ∈ W, n ≤ p v a) : n < b ^ (m - W.card) := by
  by_cases hn : n = 0
  · subst n
    exact pow_pos hb _
  · have pos : 0 < n := Nat.pos_of_ne_zero hn
    obtain ⟨v, hv⟩ := ne
    obtain ⟨x, hx, _⟩ := (((l.exact v a n).mp (all v hv)) n pos le_rfl).2
    apply h x n W ⟨v, hv⟩
    intro w hw
    obtain ⟨y, hy, old⟩ := (((l.exact w a n).mp (all w hw)) n pos le_rfl).2
    exact (f.2 a y x hy hx) ▸ old

end Lax610153Proofs
