import Lax610153Proofs.RunCharge
import Lax610153Proofs.HeavyDetours

namespace Lax610153Proofs

open Lax610153.Definitions

/-- Select the heaviest detours once for all runs. The disjoint run
families charge each hit once, and their short-class charges are absorbed
by the weight of the detours. -/
theorem detour_charge {n : ℕ} (runs : Finset (Family n)) (U E : Family n)
    (w : Fin n → ℚ) (k : Fin n → ℤ) (t B r : ℕ) (hr : 0 < r)
    (dy : ∀ i ∈ U, (2 : ℚ)^k i ≤ w i ∧ w i < (2 : ℚ)^(k i + 1))
    (disj : (runs : Set (Family n)).PairwiseDisjoint id) (cover : runs.biUnion id = U)
    (few : runs.card ≤ 3*B)
    (long : ∀ X ∈ runs, ∀ j : ℤ, let V := X.filter fun i => k i = j
      4*t ≤ V.card → V.card ≤ 8 * (V ∩ E).card) :
    ∃ D ⊆ U, D.card ≤ 100*B*t*r ∧
      (∀ i ∈ U \ D, ∀ j ∈ D, w i ≤ w j) ∧
      (∑ i ∈ U \ D, w i) ≤
        16 * (∑ i ∈ U ∩ E, w i) + 1/(2*(r : ℚ)) * ∑ i ∈ U, w i := by
  let q := 100*B*t*r
  have nonneg (i : Fin n) (hi : i ∈ U) : 0 ≤ w i :=
    (zpow_nonneg (by decide : (0 : ℚ) ≤ 2) _).trans (dy i hi).1
  obtain ⟨D, sub, size, m, mNonneg, cap, heavy, paid⟩ := heavy_detours U w nonneg q
  refine ⟨D, sub, size, fun i hi j hj => (cap i hi).trans (heavy j hj), ?_⟩
  have runSub (X : Family n) (hX : X ∈ runs) : X ⊆ U := by
    intro i hi
    rw [← cover]
    exact Finset.mem_biUnion.mpr ⟨X, hX, hi⟩
  have each (X : Family n) (hX : X ∈ runs) :
      ∑ i ∈ X \ D, w i ≤ 16 * (∑ i ∈ X ∩ E, w i) + 16*(t : ℚ)*m := by
    apply run_charge X E D w k t m mNonneg (fun i hi => dy i (runSub X hX hi)) ?_ (long X hX)
    intro i hi
    obtain ⟨inX, outside⟩ := Finset.mem_sdiff.mp hi
    exact cap i (Finset.mem_sdiff.mpr ⟨runSub X hX inX, outside⟩)
  have remaining : runs.biUnion (fun X => X \ D) = U \ D := by
    rw [← cover]
    ext i
    constructor
    · intro hi
      obtain ⟨X, hX, here⟩ := Finset.mem_biUnion.mp hi
      obtain ⟨inX, outside⟩ := Finset.mem_sdiff.mp here
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨X, hX, inX⟩, outside⟩
    · rintro hi
      obtain ⟨here, outside⟩ := Finset.mem_sdiff.mp hi
      obtain ⟨X, hX, inX⟩ := Finset.mem_biUnion.mp here
      exact Finset.mem_biUnion.mpr ⟨X, hX, Finset.mem_sdiff.mpr ⟨inX, outside⟩⟩
  have remApart : (runs : Set (Family n)).PairwiseDisjoint (fun X => X \ D) :=
    disj.mono (fun _ => Finset.sdiff_subset)
  have hitApart : (runs : Set (Family n)).PairwiseDisjoint (fun X => X ∩ E) :=
    disj.mono (fun _ => Finset.inter_subset_left)
  have hitCost : (∑ X ∈ runs, ∑ i ∈ X ∩ E, w i) = ∑ i ∈ U ∩ E, w i := by
    rw [← Finset.sum_biUnion (f := w) hitApart, ← Finset.biUnion_inter]
    change (∑ i ∈ runs.biUnion id ∩ E, w i) = _
    rw [cover]
  have coefficient : (2*r)*(runs.card*(16*t)) ≤ q := by
    calc
      _ ≤ (2*r)*((3*B)*(16*t)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ few)
      _ = 96*B*t*r := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (by decide : 96 ≤ 100)))
  have coefficientQ : (2*(r : ℚ))*((runs.card : ℚ)*(16*(t : ℚ))) ≤ (q : ℚ) := by
    exact_mod_cast coefficient
  have rPos : (0 : ℚ) < r := Nat.cast_pos.mpr hr
  have shortPaid : (runs.card : ℚ)*(16*(t : ℚ)*m) ≤ 1/(2*(r : ℚ)) * ∑ i ∈ U, w i := by
    rw [div_mul_eq_mul_div, one_mul]
    apply (le_div_iff₀ (mul_pos (by decide) rPos)).mpr
    calc
      _ = ((2*(r : ℚ))*((runs.card : ℚ)*(16*(t : ℚ))))*m := by ring
      _ ≤ (q : ℚ)*m := mul_le_mul_of_nonneg_right coefficientQ mNonneg
      _ ≤ _ := paid
  calc
    _ = ∑ X ∈ runs, ∑ i ∈ X \ D, w i := by
      rw [← Finset.sum_biUnion (f := w) remApart, remaining]
    _ ≤ ∑ X ∈ runs, (16 * (∑ i ∈ X ∩ E, w i) + 16*(t : ℚ)*m) := Finset.sum_le_sum each
    _ = 16 * (∑ i ∈ U ∩ E, w i) + (runs.card : ℚ)*(16*(t : ℚ)*m) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hitCost]
      simp [nsmul_eq_mul]
    _ ≤ _ := add_le_add le_rfl shortPaid

end Lax610153Proofs
