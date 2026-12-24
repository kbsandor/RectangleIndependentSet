import Lax610153.Strips

namespace Lax610153Proofs
open Lax610153.Strips Lax610153.TimeRanges Lax610153.Walks

theorem strip_count {U : Set Strip} {k : ℕ} (fin : U.Finite)
    (bound : ∀ u ∈ U, u.len ≤ k) :
    (locations U).Finite ∧ (locations U).ncard ≤ (k + 1) * U.ncard := by
  let pool := U ×ˢ (Finset.range (k + 1) : Set ℕ)
  have finite : pool.Finite := fin.prod (Finset.range (k + 1)).finite_toSet
  have sub : locations U ⊆ pool := by
    rintro ⟨u, i⟩ ⟨hu, hi⟩
    exact ⟨hu, Finset.mem_range.mpr (Nat.lt_succ_of_le (hi.trans (bound u hu)))⟩
  refine ⟨finite.subset sub, (Set.ncard_le_ncard sub finite).trans_eq ?_⟩
  dsimp only [pool]
  rw [Set.ncard_prod, Set.ncard_coe_finset, Finset.card_range, Nat.mul_comm]

theorem locate_unique {P : Lax610153.Walks.System} {D : Set Tick} {U : Set Strip}
    (h : Lax610153.Strips.Tiling D P U) (flip : ∀ x ∈ D, other x ∈ D)
    (z : Tick) (hz : z ∈ D) :
    ∃! p : Strip × ℕ, p ∈ locations U ∧ (z ∈ row p.1 p.2 ∨ other z ∈ row p.1 p.2) := by
  have located := h.rows (other z) (flip z hz)
  obtain ⟨p, ⟨hp, x, hx, same⟩, unique⟩ := located
  have rowMember : z ∈ row p.1 p.2 ∨ other z ∈ row p.1 p.2 := by
    by_cases sense : (p.1.route x p.2).2 = z.2
    · exact Or.inl ⟨x, hx, Prod.ext same sense⟩
    · exact Or.inr ⟨x, hx, Prod.ext same (Bool.eq_not_of_ne sense)⟩
  refine ⟨p, ⟨hp, rowMember⟩, ?_⟩
  rintro q ⟨hq, ⟨x, hx, eq⟩ | ⟨x, hx, eq⟩⟩
  · have pos := congrArg Prod.fst eq
    exact unique q ⟨hq, x, hx, pos⟩
  · exact unique q ⟨hq, x, hx, congrArg Prod.fst eq⟩

end Lax610153Proofs
