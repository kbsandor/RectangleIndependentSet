import Lax610153.BandMaps

namespace Lax610153Proofs
open Lax610153.BandMaps

/-- The union of two relations is covered by the bands covering their domains. -/
theorem domain_or {P Q : Lax610153.Walks.System} {a b : ℕ}
    (cp : domainCost P a) (cq : domainCost Q b) :
    domainCost (fun x y => P x y ∨ Q x y) (a + b) := by
  obtain ⟨F, finiteF, sizeF, bandF, coverF⟩ := cp
  obtain ⟨G, finiteG, sizeG, bandG, coverG⟩ := cq
  refine ⟨F ∪ G, finiteF.union finiteG,
    (Set.ncard_union_le F G).trans (Nat.add_le_add sizeF sizeG),
    fun I hI => hI.elim (bandF I) (bandG I), ?_⟩
  rw [Set.sUnion_union, coverF, coverG]
  ext x
  change (∃ y, P x y) ∨ (∃ y, Q x y) ↔ ∃ y, P x y ∨ Q x y
  exact exists_or.symm

/-- A finite union is covered by the bands of its component domains. -/
theorem domain_union {ι : Type} {S : Set ι} (fin : S.Finite)
    (Q : ι → Lax610153.Walks.System) (b : ι → ℕ)
    (price : ∀ i ∈ S, domainCost (Q i) (b i)) :
    domainCost (fun x y => ∃ i ∈ S, Q i x y) (∑ i ∈ fin.toFinset, b i) := by
  classical
  have finiteUnion (t : Finset ι) (ht : ∀ i ∈ t, domainCost (Q i) (b i)) :
      domainCost (fun x y => ∃ i ∈ t, Q i x y) (∑ i ∈ t, b i) := by
    induction t using Finset.induction_on with
    | empty =>
      refine ⟨∅, Set.finite_empty, by simp, by simp, ?_⟩
      ext x
      simp [dom]
    | @insert i t fresh ih =>
      rw [Finset.sum_insert fresh]
      have unionEq : (fun x y => ∃ j ∈ insert i t, Q j x y) =
          (fun x y => Q i x y ∨ ∃ j ∈ t, Q j x y) := by
        funext x y
        apply propext
        constructor
        · rintro ⟨j, hj, edge⟩
          rcases Finset.mem_insert.mp hj with rfl | rest
          · exact Or.inl edge
          · exact Or.inr ⟨j, rest, edge⟩
        · rintro (edge | ⟨j, hj, edge⟩)
          · exact ⟨i, Finset.mem_insert_self i t, edge⟩
          · exact ⟨j, Finset.mem_insert_of_mem hj, edge⟩
      rw [unionEq]
      exact domain_or (ht i (Finset.mem_insert_self i t))
        (ih (fun j hj => ht j (Finset.mem_insert_of_mem hj)))
  simpa only [Set.Finite.mem_toFinset] using
    finiteUnion fin.toFinset (fun i hi => price i (fin.mem_toFinset.mp hi))

/-- A common bound for each component yields a linear bound in the index count. -/
theorem domain_union_le {ι : Type} {S : Set ι} (fin : S.Finite)
    (Q : ι → Lax610153.Walks.System) {b : ℕ}
    (price : ∀ i ∈ S, domainCost (Q i) b) :
    domainCost (fun x y => ∃ i ∈ S, Q i x y) (S.ncard * b) := by
  simpa only [Finset.sum_const, Nat.nsmul_eq_mul, Set.ncard_eq_toFinset_card S fin] using
    domain_union fin Q (fun _ => b) price

end Lax610153Proofs
