import Lax610153.Detours

namespace Lax610153Proofs

open Lax610153.Definitions

/-- Add a nonempty disjoint charge class while preserving the existing classes. -/
theorem charge_extend {n : ℕ} {H U : Family n} (G : Finset (Family n))
    (dis : (G : Set (Family n)).PairwiseDisjoint id) (all : G.biUnion id = H)
    (apart : Disjoint U H) {B : Family n → Prop}
    (old : ∀ Y ∈ G, B Y) (new : U.Nonempty → B U) :
    ∃ J : Finset (Family n), (J : Set (Family n)).PairwiseDisjoint id ∧
      J.biUnion id = U ∪ H ∧ J.card ≤ G.card+1 ∧ ∀ Y ∈ J, B Y := by
  classical
  by_cases hit : U.Nonempty
  · refine ⟨insert U G, ?_, ?_, Finset.card_insert_le U G, ?_⟩
    · rw [Finset.coe_insert]
      apply dis.insert
      intro Y hY _
      apply apart.mono_right
      rw [← all]
      exact Finset.subset_biUnion_of_mem id hY
    · rw [Finset.biUnion_insert, all, id_eq]
    · intro Y hY
      rcases Finset.mem_insert.mp hY with rfl | prior
      · exact new hit
      · exact old Y prior
  · have empty : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hit
    exact ⟨G, dis, by simpa [empty] using all, Nat.le_succ _, old⟩

/-- Initialize the charge family with at most one class. -/
theorem charge_single {n : ℕ} {U : Family n} {B : Family n → Prop}
    (new : U.Nonempty → B U) :
    ∃ J : Finset (Family n), (J : Set (Family n)).PairwiseDisjoint id ∧
      J.biUnion id = U ∧ J.card ≤ 1 ∧ ∀ Y ∈ J, B Y := by
  simpa using charge_extend (H := ∅) (U := U) (B := B) ∅
    (by simp) (by simp) (by simp) (by simp) new

end Lax610153Proofs
