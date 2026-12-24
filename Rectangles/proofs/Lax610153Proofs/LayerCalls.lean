import Lax610153.SearchCounts

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.DynamicProgram Lax610153.SearchCounts

theorem layer_calls {n : ℕ} (D : Descriptions n) (W : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (v : Fin n → ℚ) (k : ℕ) :
    (layers D W G v k).2 ≤ (states D).card * (childTree D (states D).card W).2 := by
  let accumulated (j : ℕ) := (states D).filter fun X => 0 < X.card ∧ X.card ≤ j
  let calls := (childTree D (states D).card W).2
  have exactCalls (j : ℕ) : (layers D W G v j).2 = (accumulated j).card * calls := by
    induction j with
    | zero =>
      have empty : accumulated 0 = ∅ := by
        ext X
        simp only [accumulated,Finset.mem_filter,Finset.notMem_empty,iff_false]
        rintro ⟨_,pos,le⟩
        omega
      simp [layers,empty]
    | succ j ih =>
      let current := (states D).filter fun X => X.card = j+1
      have apart : Disjoint (accumulated j) current := by
        rw [Finset.disjoint_left]
        intro X first second
        have lo := (Finset.mem_filter.mp first).2.2
        have eq := (Finset.mem_filter.mp second).2
        omega
      have partition : accumulated (j+1) = accumulated j ∪ current := by
        ext X
        simp only [accumulated,current,Finset.mem_filter,Finset.mem_union]
        constructor
        · rintro ⟨mem,pos,le⟩
          by_cases eq : X.card = j+1
          · exact Or.inr ⟨mem,eq⟩
          · exact Or.inl ⟨mem,pos,by omega⟩
        · rintro (⟨mem,pos,le⟩ | ⟨mem,eq⟩)
          · exact ⟨mem,pos,by omega⟩
          · exact ⟨mem,by omega,eq.le⟩
      change (layers D W G v j).2 + (∑ X ∈ current, calls) =
        (accumulated (j+1)).card * calls
      rw [ih,partition,Finset.card_union_of_disjoint apart,Nat.add_mul,Finset.sum_const,
        Nat.nsmul_eq_mul]
  rw [exactCalls k]
  exact Nat.mul_le_mul_right calls (Finset.card_le_card (Finset.filter_subset _ _))

end Lax610153Proofs
