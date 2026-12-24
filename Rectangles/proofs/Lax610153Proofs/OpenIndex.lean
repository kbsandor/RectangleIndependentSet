import Mathlib.Data.Nat.Basic

namespace Lax610153Proofs

theorem opening_order {s u : ℕ} (hs : 0 < s) (hu : 0 < u) :
    (∀ j : ℕ, j < s * u → j / u < s ∧ j % u < u ∧ j = j / u * u + j % u) ∧
    (∀ a b : ℕ, a < s → b < u →
      a * u + b < s * u ∧ (a * u + b) / u = a ∧ (a * u + b) % u = b) ∧
    (∀ j : ℕ, j + 1 < s * u →
      ((j % u + 1 < u ∧ (j + 1) / u = j / u ∧ (j + 1) % u = j % u + 1) ∨
        (j % u + 1 = u ∧ (j + 1) / u = j / u + 1 ∧ (j + 1) % u = 0))) ∧
    ((s * u - 1) / u = s - 1 ∧ (s * u - 1) % u = u - 1) := by
  have coords (a b : ℕ) (hb : b < u) : (a * u + b) / u = a ∧ (a * u + b) % u = b := by
    refine ⟨?_, Nat.mul_add_mod_of_lt hb⟩
    rw [Nat.mul_comm a u, Nat.mul_add_div hu, Nat.div_eq_of_lt hb, Nat.add_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    exact ⟨(Nat.div_lt_iff_lt_mul hu).mpr hj, Nat.mod_lt j hu, (Nat.div_add_mod' j u).symm⟩
  · intro a b ha hb
    have inRow : a * u + b < (a + 1) * u := by
      rw [Nat.succ_mul]
      exact Nat.add_lt_add_left hb _
    exact ⟨Nat.lt_of_lt_of_le inRow (Nat.mul_le_mul_right u (Nat.succ_le_of_lt ha)), coords a b hb⟩
  · intro j _
    have next : j + 1 = j / u * u + (j % u + 1) := by
      rw [← Nat.add_assoc, Nat.div_add_mod']
    by_cases inRow : j % u + 1 < u
    · exact Or.inl ⟨inRow, by simpa only [← next] using coords (j / u) _ inRow⟩
    · have carry : j % u + 1 = u := le_antisymm (Nat.succ_le_of_lt (Nat.mod_lt j hu)) (Nat.le_of_not_gt inRow)
      have newRow : j + 1 = (j / u + 1) * u + 0 := by
        rw [next, carry, Nat.succ_mul, Nat.add_zero]
      exact Or.inr ⟨carry, by simpa only [← newRow] using coords (j / u + 1) 0 hu⟩
  · have product : s * u = (s - 1) * u + u := by
      calc
        s * u = (s - 1 + 1) * u := congrArg (fun a => a * u)
          (Nat.sub_add_cancel (Nat.one_le_of_lt hs)).symm
        _ = _ := Nat.succ_mul _ _
    have last : s * u - 1 = (s - 1) * u + (u - 1) := by
      rw [product]
      omega
    rw [last]
    exact coords (s - 1) (u - 1) (by omega)

end Lax610153Proofs
