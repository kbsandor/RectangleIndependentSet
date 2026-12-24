import Lax610153Proofs.DyadicLoss
import Lax610153Proofs.HeavyDetours

namespace Lax610153Proofs

open Lax610153.Definitions

/-- In a run, charge the original long classes to their hits and the
remaining short classes to the largest undetoured weight. -/
theorem run_charge {n : ℕ} (U E D : Family n) (w : Fin n → ℚ) (k : Fin n → ℤ)
    (t : ℕ) (m : ℚ) (nn : 0 ≤ m)
    (dy : ∀ i ∈ U, (2 : ℚ)^k i ≤ w i ∧ w i < (2 : ℚ)^(k i + 1))
    (cap : ∀ i ∈ U \ D, w i ≤ m)
    (long : ∀ j : ℤ, let V := U.filter fun i => k i = j
      4*t ≤ V.card → V.card ≤ 8 * (V ∩ E).card) :
    ∑ i ∈ U \ D, w i ≤ 16 * (∑ i ∈ U ∩ E, w i) + 16*(t : ℚ)*m := by
  classical
  let V (j : ℤ) := U.filter fun i => k i = j
  let J := U.image k
  let big (i : Fin n) := 4*t ≤ (V (k i)).card
  let H := (U \ D).filter big
  let L := (U \ D).filter fun i => ¬ big i
  have nonneg (i : Fin n) (hi : i ∈ U) : 0 ≤ w i :=
    (zpow_nonneg (by decide : (0 : ℚ) ≤ 2) _).trans (dy i hi).1
  have hitSub : U ∩ E ⊆ U := Finset.inter_subset_left
  have hSub : H ⊆ U := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have lSub : L ⊆ U := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have shortBound : ∑ i ∈ L, w i ≤ 16*(t : ℚ)*m := by
    apply short_loss L k w t m nn (fun i hi => dy i (lSub hi))
      (fun i hi => cap i (Finset.mem_filter.mp hi).1)
    intro j hj
    obtain ⟨i, hi, cls⟩ := Finset.mem_image.mp hj
    have small : ¬ 4*t ≤ (V j).card := cls ▸ (Finset.mem_filter.mp hi).2
    have subset : (L.filter fun u => k u = j) ⊆ V j := by
      intro u hu
      obtain ⟨hl, level⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨lSub hl, level⟩
    exact (Finset.card_le_card subset).trans (Nat.le_of_lt (lt_of_not_ge small))
  have sameClass (j : ℤ) (i : Fin n) (hi : i ∈ V j) (q : Fin n) (hq : q ∈ V j) :
      w i ≤ 2 * w q := by
    obtain ⟨iu, ki⟩ := Finset.mem_filter.mp hi
    obtain ⟨qu, kq⟩ := Finset.mem_filter.mp hq
    calc
      w i ≤ (2 : ℚ)^(k i + 1) := (dy i iu).2.le
      _ = 2 * (2 : ℚ)^k q := by
        rw [ki, kq, zpow_add₀ (by decide : (2 : ℚ) ≠ 0), zpow_one, mul_comm]
      _ ≤ 2 * w q := mul_le_mul_of_nonneg_left (dy q qu).1 (by decide)
  have each (j : ℤ) (_ : j ∈ J) :
      ∑ i ∈ H.filter (fun i => k i = j), w i ≤
        16 * ∑ i ∈ (U ∩ E).filter (fun i => k i = j), w i := by
    by_cases large : 4*t ≤ (V j).card
    · have sub : (H.filter fun i => k i = j) ⊆ V j := by
        intro i hi
        obtain ⟨ih, cls⟩ := Finset.mem_filter.mp hi
        exact Finset.mem_filter.mpr ⟨hSub ih, cls⟩
      have hitEq : V j ∩ E = (U ∩ E).filter (fun i => k i = j) := by
        ext i
        simp only [V, Finset.mem_inter, Finset.mem_filter]
        tauto
      rw [← hitEq]
      exact (Finset.sum_le_sum_of_subset_of_nonneg sub
        (fun i hi _ => nonneg i (Finset.mem_filter.mp hi).1)).trans
        (long_weight (V j) E w (fun i hi => nonneg i (Finset.mem_filter.mp hi).1)
          (sameClass j) (long j large))
    · have empty : (H.filter fun i => k i = j) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        obtain ⟨hH, cls⟩ := Finset.mem_filter.mp hi
        exact large (cls ▸ (Finset.mem_filter.mp hH).2)
      rw [empty, Finset.sum_empty]
      apply mul_nonneg (by decide)
      exact Finset.sum_nonneg (fun i hi => nonneg i (hitSub (Finset.mem_filter.mp hi).1))
  have heavyBound : (∑ i ∈ H, w i) ≤ 16 * ∑ i ∈ U ∩ E, w i := by
    calc
      _ = ∑ j ∈ J, ∑ i ∈ H.filter (fun i => k i = j), w i :=
        (Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem k (hSub hi)) w).symm
      _ ≤ ∑ j ∈ J, 16 * ∑ i ∈ (U ∩ E).filter (fun i => k i = j), w i :=
        Finset.sum_le_sum each
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to
          (fun i hi => Finset.mem_image_of_mem k (hitSub hi))]
  calc
    _ = (∑ i ∈ H, w i) + ∑ i ∈ L, w i :=
      (Finset.sum_filter_add_sum_filter_not _ big w).symm
    _ ≤ _ := add_le_add heavyBound shortBound

end Lax610153Proofs
