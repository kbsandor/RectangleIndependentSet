import Mathlib.Data.Fintype.Card

namespace Lax610153Proofs

/-- The maximizing index shares the common prefix, so the old bound applies
after adding it to the visited set. The extra index pays for the factor in the
mixed walk length bound. -/
theorem mixed_walk_bound {m b j l : ℕ} (V : Finset (Fin m)) (v : Fin m)
    (score : Fin m → ℕ) (hne : V.Nonempty) (drop : v ∉ V)
    (best : ∀ w, score w ≤ score v) (prefixes : ∀ w ∈ V, l ≤ score w)
    (old : ∀ W : Finset (Fin m), W.Nonempty →
      (∀ w ∈ W, l ≤ score w) → l < b ^ (m - W.card))
    (length : j + 1 ≤ b * (l + 1)) : j < b ^ (m - V.card) := by
  obtain ⟨w, hw⟩ := hne
  have hscore : l ≤ score v := (prefixes w hw).trans (best w)
  have hprefix : ∀ u ∈ insert v V, l ≤ score u := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | huV
    · exact hscore
    · exact prefixes u huV
  have hsmall := old (insert v V) ⟨v, Finset.mem_insert_self v V⟩ hprefix
  have hcard := Finset.card_insert_of_notMem drop
  have hle := card_finset_fin_le (insert v V)
  have hexp : m - V.card = (m - (insert v V).card) + 1 := by omega
  apply Nat.lt_of_succ_le
  calc
    j + 1 ≤ b * (l + 1) := length
    _ ≤ b * b ^ (m - (insert v V).card) := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hsmall)
    _ = b ^ (m - V.card) := by rw [hexp, Nat.pow_succ, Nat.mul_comm b]

end Lax610153Proofs
