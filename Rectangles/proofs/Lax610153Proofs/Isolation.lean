import Lax610153Proofs.Comparison

namespace Lax610153Proofs
open Finset Lax610153.Definitions Lax610153.Ranking Lax610153.Regions
open Lax610153.Dissection Lax610153.DynamicProgram Lax263307.WeightedIndependentSet

variable {n : ℕ} (B : Fin n → Box ℕ) (W : ℕ)

/-- Isolation alone forces independence. The compared family need not be
given as independent to the comparison theorem. -/
theorem isolation_independent (hb : ∀ i, proper (B i)) {P : Region} {S : Family n}
    (tree : Isolates B W P S) : S ⊆ inside B P ∧ (graph B).IsIndepSet S := by
  induction tree with
  | leaf _ _ _ _ small within =>
    exact ⟨within, fun _ hi _ hj ne => (ne (Finset.card_le_one_iff.mp small hi hj)).elim⟩
  | split P children T _ _ sub _ apart _ _ ih =>
    refine ⟨biUnion_subset.mpr fun Q hq => (ih Q hq).1.trans (inside_mono B (sub Q hq)), ?_⟩
    intro i hi j hj ne
    obtain ⟨Q, hq, qi⟩ := mem_biUnion.mp hi
    obtain ⟨U, hu, uj⟩ := mem_biUnion.mp hj
    by_cases same : Q = U
    · subst U
      exact (ih Q hq).2 qi uj ne
    · exact (inside_compatible B hb (apart hq hu same)).2 i ((ih Q hq).1 qi)
        j ((ih U hu).1 uj)

end Lax610153Proofs
