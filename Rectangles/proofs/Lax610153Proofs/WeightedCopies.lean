import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

namespace Lax610153Proofs

open scoped BigOperators

/-- A product of the positive denominators clears all weights simultaneously.
Each multiplicity is natural, including when the corresponding weight is zero. -/
theorem clear_weight_denominators {ι : Type} (S : Finset ι) (w : ι → ℚ)
    (nonneg : ∀ i ∈ S, 0 ≤ w i) :
    ∃ D : ℕ, 0 < D ∧ ∃ n : ι → ℕ, ∀ i ∈ S, (D : ℚ) * w i = (n i : ℚ) := by
  classical
  let D := ∏ i ∈ S, (w i).den
  have pos : 0 < D := Finset.prod_pos (fun i _ => (w i).den_pos)
  let n (i : ι) := (∏ j ∈ S.erase i, (w j).den) * (w i).num.toNat
  refine ⟨D, pos, n, ?_⟩
  intro i hi
  have numerator : 0 ≤ (w i).num := Rat.num_nonneg.mpr (nonneg i hi)
  have cancel : ((w i).den : ℚ) * w i = ((w i).num : ℚ) := by
    have denom : ((w i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (w i).den_ne_zero
    calc
      _ = ((w i).den : ℚ) * (((w i).num : ℚ) / ((w i).den : ℚ)) :=
        congrArg (fun q : ℚ => ((w i).den : ℚ) * q) (Rat.num_div_den (w i)).symm
      _ = _ := by rw [mul_comm, div_mul_cancel₀ _ denom]
  have castNumerator : ((w i).num.toNat : ℚ) = ((w i).num : ℚ) := by
    simpa only [Int.cast_natCast] using
      congrArg (fun k : ℤ => (k : ℚ)) (Int.toNat_of_nonneg numerator)
  change ((∏ j ∈ S, (w j).den : ℕ) : ℚ) * w i =
    (((∏ j ∈ S.erase i, (w j).den) * (w i).num.toNat : ℕ) : ℚ)
  rw [← Finset.prod_erase_mul S (fun j => (w j).den) hi, Nat.cast_mul, Nat.cast_mul,
    mul_assoc, cancel, castNumerator]

private def copy_fiber {ι : Type} (n : ι → ℕ) (i : ι) : Finset (ι × ℕ) :=
  ({i} : Finset ι) ×ˢ Finset.range (n i)

/-- The finite family with copy numbers from zero to one below the multiplicity. -/
noncomputable def indexed_copies {ι : Type} (S : Finset ι) (n : ι → ℕ) : Finset (ι × ℕ) := by
  classical
  exact S.biUnion (copy_fiber n)

theorem mem_indexed_copies {ι : Type} {S : Finset ι} {n : ι → ℕ} {p : ι × ℕ} :
    p ∈ indexed_copies S n ↔ p.1 ∈ S ∧ p.2 < n p.1 := by
  classical
  simp only [indexed_copies, Finset.mem_biUnion, copy_fiber, Finset.mem_product,
    Finset.mem_singleton, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl, hk⟩
    exact ⟨hi, hk⟩
  · exact fun ⟨hi, hk⟩ => ⟨p.1, hi, rfl, hk⟩

theorem card_indexed_copies {ι : Type} (S : Finset ι) (n : ι → ℕ) :
    (indexed_copies S n).card = ∑ i ∈ S, n i := by
  classical
  have disjoint : (S : Set ι).PairwiseDisjoint (copy_fiber n) := by
    intro i _ j _ ne
    apply Finset.disjoint_left.mpr
    intro p hi hj
    have pi := Finset.mem_singleton.mp (Finset.mem_product.mp hi).1
    have pj := Finset.mem_singleton.mp (Finset.mem_product.mp hj).1
    exact ne (pi.symm.trans pj)
  rw [indexed_copies, Finset.card_biUnion disjoint]
  simp [copy_fiber]

private theorem cast_card_indexed_copies {ι : Type} {D : ℕ} (S : Finset ι) (n : ι → ℕ)
    (w : ι → ℚ) (scale : ∀ i ∈ S, (D : ℚ) * w i = (n i : ℚ)) :
    ((indexed_copies S n).card : ℚ) = (D : ℚ) * ∑ i ∈ S, w i := by
  rw [card_indexed_copies, Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i hi => (scale i hi).symm)

/-- The projection of a retained family of copies recovers at least its retained
fraction of the original weight. Each represented index has a retained copy
selected by the same choice function. -/
theorem retained_copy_weights {ι : Type} {S : Finset ι} {n : ι → ℕ} {D : ℕ}
    {w : ι → ℚ} {T : Finset (ι × ℕ)} {ρ : ℚ} (positive : 0 < D)
    (scale : ∀ i ∈ S, (D : ℚ) * w i = (n i : ℚ))
    (kept : T ⊆ indexed_copies S n)
    (enough : (1 - ρ) * ((indexed_copies S n).card : ℚ) ≤ (T.card : ℚ)) :
    ∃ R : Finset ι, R ⊆ S ∧ (∀ i, i ∈ R ↔ ∃ k, (i, k) ∈ T) ∧
      (∃ pick : ι → ℕ, ∀ i ∈ R, (i, pick i) ∈ T) ∧
      (1 - ρ) * (∑ i ∈ S, w i) ≤ ∑ i ∈ R, w i := by
  classical
  let R := T.image Prod.fst
  have represented (i : ι) : i ∈ R ↔ ∃ k, (i, k) ∈ T := by
    constructor
    · intro hi
      obtain ⟨⟨j, k⟩, h, eq⟩ := Finset.mem_image.mp hi
      exact ⟨k, eq ▸ h⟩
    · rintro ⟨k, hk⟩
      exact Finset.mem_image.mpr ⟨(i, k), hk, rfl⟩
  have sub : R ⊆ S := by
    intro i hi
    obtain ⟨k, hk⟩ := (represented i).mp hi
    exact (mem_indexed_copies.mp (kept hk)).1
  have select : ∃ pick : ι → ℕ, ∀ i ∈ R, (i, pick i) ∈ T := by
    let pick (i : ι) := if hi : i ∈ R then ((represented i).mp hi).choose else 0
    refine ⟨pick, ?_⟩
    intro i hi
    simpa only [pick, dif_pos hi] using ((represented i).mp hi).choose_spec
  refine ⟨R, sub, represented, select, ?_⟩
  have within : T ⊆ indexed_copies R n := by
    intro p hp
    exact mem_indexed_copies.mpr ⟨(represented p.1).mpr ⟨p.2, hp⟩,
      (mem_indexed_copies.mp (kept hp)).2⟩
  have cardBound : (T.card : ℚ) ≤ ((indexed_copies R n).card : ℚ) :=
    Nat.cast_le.mpr (Finset.card_le_card within)
  have allScale := cast_card_indexed_copies S n w scale
  have retainedScale := cast_card_indexed_copies R n w (fun i hi => scale i (sub hi))
  have pos : (0 : ℚ) < D := Nat.cast_pos.mpr positive
  refine (mul_le_mul_iff_right₀ pos).mp ?_
  rw [mul_left_comm, ← allScale, ← retainedScale]
  exact enough.trans cardBound

end Lax610153Proofs
