import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.DivMod

namespace Lax610153Proofs
open scoped BigOperators

private theorem quotient_changes {d : ℤ} (hd : 0 < d) (a : ℤ) :
    (a - 1) / d ≠ a / d ↔ a % d = 0 := by
  have split_a := Int.emod_add_mul_ediv a d
  have nonneg := Int.emod_nonneg a hd.ne'
  have upper := Int.emod_lt_of_pos a hd
  by_cases zero : a % d = 0
  · have previous : (a - 1) / d = a / d - 1 :=
      ((Int.ediv_emod_unique (r := d - 1) hd).mpr
        ⟨by rw [Int.mul_sub, Int.mul_one]; omega, by omega, by omega⟩).1
    simp [previous, zero]
  · have previous : (a - 1) / d = a / d :=
      ((Int.ediv_emod_unique (r := a % d - 1) hd).mpr
        ⟨by omega, by omega, by omega⟩).1
    simp [previous, zero]

/-- Among the `s` shifts of the block boundaries, exactly one separates `i` and `i + 1`. -/
theorem block_residue {s : ℕ} (hs : 0 < s) (i : ℤ) :
    ∃! r : Fin s, (i - (r.val : ℤ)) / (s : ℤ) ≠ (i + 1 - (r.val : ℤ)) / (s : ℤ) := by
  have hs_int : (0 : ℤ) < s := Int.natCast_pos.mpr hs
  have crosses (r : Fin s) :
      (i - (r.val : ℤ)) / (s : ℤ) ≠ (i + 1 - (r.val : ℤ)) / (s : ℤ) ↔
        (i + 1) % (s : ℤ) = (r.val : ℤ) := by
    have residue : (r.val : ℤ) % (s : ℤ) = (r.val : ℤ) :=
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)
    rw [show i - (r.val : ℤ) = (i + 1 - (r.val : ℤ)) - 1 by omega,
      quotient_changes hs_int, ← Int.emod_eq_emod_iff_emod_sub_eq_zero, residue]
  have nonneg : 0 ≤ (i + 1) % (s : ℤ) := Int.emod_nonneg _ hs_int.ne'
  have upper : (i + 1) % (s : ℤ) < s := Int.emod_lt_of_pos _ hs_int
  let r : Fin s := ⟨((i + 1) % (s : ℤ)).toNat, by omega⟩
  have cast_r : (r.val : ℤ) = (i + 1) % (s : ℤ) := Int.toNat_of_nonneg nonneg
  refine ⟨r, (crosses r).mpr cast_r.symm, ?_⟩
  intro v hv
  apply Fin.ext
  have cast_v : (i + 1) % (s : ℤ) = (v.val : ℤ) := (crosses v).mp hv
  exact Int.ofNat.inj (cast_v.symm.trans cast_r.symm)

/-- Some shift deletes at most a fraction `1 / s` of the indexed returns. -/
theorem return_loss {ι : Type} {s : ℕ} (hs : 0 < s) (A : Finset ι) (index : ι → ℤ) :
    ∃ r : Fin s, s * (A.filter (fun i => (index i - (r.val : ℤ)) / (s : ℤ) ≠
      (index i + 1 - (r.val : ℤ)) / (s : ℤ))).card ≤ A.card := by
  let cut (i : ι) (r : Fin s) : Prop :=
    (index i - (r.val : ℤ)) / (s : ℤ) ≠ (index i + 1 - (r.val : ℤ)) / (s : ℤ)
  let shift (i : ι) : Fin s := (block_residue hs (index i)).choose
  have cuts (i : ι) (r : Fin s) : cut i r ↔ shift i = r := by
    obtain ⟨hr, unique⟩ := (block_residue hs (index i)).choose_spec
    exact ⟨fun h => (unique r h).symm, fun e => e ▸ hr⟩
  have count (r : Fin s) : (A.filter (fun i => cut i r)) = A.filter (fun i => shift i = r) := by
    ext i
    simp only [Finset.mem_filter, cuts]
  have total : (∑ r : Fin s, (A.filter (fun i => shift i = r)).card) = A.card := by
    simpa using Finset.sum_card_fiberwise_eq_card_filter A Finset.univ shift
  have hsum : (∑ r : Fin s, s * (A.filter (fun i => shift i = r)).card) ≤
      ∑ _r : Fin s, A.card := by
    rw [← Finset.mul_sum, total]
    simp
  have nonempty : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs⟩, Finset.mem_univ _⟩
  obtain ⟨r, _, hr⟩ := Finset.exists_le_of_sum_le nonempty hsum
  refine ⟨r, ?_⟩
  change s * (A.filter (fun i => cut i r)).card ≤ A.card
  rwa [count]

end Lax610153Proofs
