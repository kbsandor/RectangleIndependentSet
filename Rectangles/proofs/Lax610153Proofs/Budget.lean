import Lax610153.Tabulation

namespace Lax610153Proofs

open Finset Lax610153.DynamicProgram Lax610153.Definitions
open Lax610153.Tabulation

variable {n : ℕ} (D : Descriptions n)

theorem generate_spec (k B : ℕ) (C : Finset (Family n)) :
    C ∈ generate D k B ↔ C ⊆ states D ∧ C.card ≤ k ∧ (∑ Y ∈ C, cost D Y) ≤ B := by
  induction k generalizing B C with
  | zero =>
      rw [generate, mem_singleton]
      constructor
      · rintro rfl
        simp
      · exact fun h => card_eq_zero.mp (Nat.eq_zero_of_le_zero h.2.1)
  | succ k ih =>
      rw [generate, mem_insert]
      constructor
      · rintro (rfl | hC)
        · simp
        obtain ⟨Y, hY, hC⟩ := mem_biUnion.mp hC
        obtain ⟨hY, hcost⟩ := mem_filter.mp hY
        obtain ⟨C', hC', rfl⟩ := mem_image.mp hC
        obtain ⟨hsub, hcard, hsum⟩ := (ih _ _).mp hC'
        refine ⟨insert_subset hY hsub, (card_insert_le _ _).trans (Nat.succ_le_succ hcard), ?_⟩
        by_cases hmem : Y ∈ C'
        · simpa only [insert_eq_of_mem hmem] using hsum.trans (Nat.sub_le B _)
        · rw [sum_insert hmem]
          omega
      · rintro ⟨hsub, hcard, hsum⟩
        by_cases hEmpty : C = ∅
        · exact Or.inl hEmpty
        obtain ⟨Y, hY⟩ := nonempty_iff_ne_empty.mpr hEmpty
        let C' := C.erase Y
        have hRebuild : insert Y C' = C := insert_erase hY
        have hSub' : C' ⊆ states D := (erase_subset Y C).trans hsub
        have hCard' : C'.card ≤ k := by
          have hErase : C'.card + 1 = C.card := card_erase_add_one hY
          omega
        have hSum' : cost D Y + (∑ Z ∈ C', cost D Z) ≤ B := by
          calc
            _ = ∑ Z ∈ insert Y C', cost D Z := (sum_insert (notMem_erase Y C)).symm
            _ ≤ B := hRebuild ▸ hsum
        refine Or.inr (mem_biUnion.mpr ⟨Y, mem_filter.mpr ⟨hsub hY, by omega⟩, ?_⟩)
        exact mem_image.mpr ⟨C', (ih _ _).mpr ⟨hSub', hCard', by omega⟩, hRebuild⟩

theorem budget_transitions (W : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (X : Family n) :
    (generate D (states D).card W).filter (Admissible D W G X) = transitions D W G X := by
  ext C
  simp only [transitions, mem_filter, mem_powerset, generate_spec]
  constructor
  · rintro ⟨⟨hsub, _, _⟩, hAd⟩
    exact ⟨hsub, hAd⟩
  · rintro ⟨hsub, hAd⟩
    exact ⟨⟨hsub, card_le_card hsub, hAd.2.2.2⟩, hAd⟩


end Lax610153Proofs
