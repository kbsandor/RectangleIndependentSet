import Lax610153Proofs.OldLengths

namespace Lax610153Proofs
open Lax610153.TimeRanges Lax610153.Walks Lax610153.Availability
variable {m b : ℕ} {X : ListOfWalks m}

/-- Among all versions with the greatest old length use the least
index. The same rule applies at interpolated copies. -/
theorem indexed_lengths (hm : 0 < m) (hb : 0 < b) (h : invariant b X)
    (F : Lax610153.Walks.System) (U : Systems m) :
    ∃ p winner, Lengths F U X p winner ∧
      ∀ v a, p v a = p (winner a) a → winner a ≤ v := by
  obtain ⟨p,w,len⟩ := old_lengths hm hb h F U
  have chooseAt (a : Tick) : ∃ i, p i a = p (w a) a ∧ ∀ j, p j a = p (w a) a → i ≤ j := by
    let W := {j | p j a = p (w a) a}
    obtain ⟨i,hi,small⟩ := W.exists_min_image id (Set.toFinite _) ⟨w a,rfl⟩
    exact ⟨i,hi,small⟩
  choose i hi least using chooseAt
  exact ⟨p,i,⟨len.exact,fun v a => (len.best v a).trans_eq (hi a).symm⟩,
    fun v a eq => least a v (eq.trans (hi a))⟩

theorem same_winner {F : Lax610153.Walks.System} {U : Systems m} {p : Scores m}
    {w : Tick → Fin m} (len : Lengths F U X p w)
    (least : ∀ v a, p v a = p (w a) a → w a ≤ v) {x y : Tick}
    (same : ∀ v, p v x = p v y) : w x = w y := by
  have high := len.best (w x) y
  have low := len.best (w y) x
  rw [← same,← same] at high
  exact le_antisymm (least _ _ (le_antisymm low high))
    (least _ _ (by rw [← same,← same]; exact le_antisymm high low))

end Lax610153Proofs
