import Lax610153.ShellWindows
import Lax610153Proofs.OrientationTail

/-!
# Affected weight of comparable shell windows
-/

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.ShellWindows
open scoped Classical
open Finset

private theorem window_union_weight_le {n : ℕ} (A : Finset (Family n)) (w : Fin n → ℝ)
    (nn : ∀ W ∈ A, ∀ i ∈ W, 0 ≤ w i) :
    (∑ i ∈ A.biUnion id, w i) ≤ ∑ W ∈ A, ∑ i ∈ W, w i := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert W A hW ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hW]
    have overlap : 0 ≤ ∑ i ∈ W ∩ A.biUnion id, w i :=
      Finset.sum_nonneg fun i hi => nn W (Finset.mem_insert_self _ _) i (Finset.mem_inter.mp hi).1
    calc
      _ ≤ (∑ i ∈ W ∪ A.biUnion id, w i) + ∑ i ∈ W ∩ A.biUnion id, w i :=
        le_add_of_nonneg_right overlap
      _ = (∑ i ∈ W, w i) + ∑ i ∈ A.biUnion id, w i := Finset.sum_union_inter
      _ ≤ _ := add_le_add le_rfl (ih fun Q hQ => nn Q (Finset.mem_insert_of_mem hQ))

private theorem sum_window_weights {n : ℕ} (V : Family n) (A : Finset (Family n))
    (t : ℕ) (size : ∀ W ∈ A, W ⊆ V ∧ W.card = t) (cards : A.card ≤ 2 * V.card * t)
    (w : Fin n → ℝ) (nn : ∀ i ∈ V, 0 ≤ w i)
    (comp : ∀ i ∈ V, ∀ j ∈ V, w i ≤ 2 * w j) :
    (∑ W ∈ A, ∑ i ∈ W, w i) ≤ 4 * (t : ℝ)^2 * ∑ i ∈ V, w i := by
  let score (W : Family n) := ∑ i ∈ W, w i
  have window (W : Family n) (hW : W ∈ A) :
      (V.card : ℝ) * score W ≤ 2 * (t : ℝ) * score V := by
    obtain ⟨sub, count⟩ := size W hW
    calc
      _ = ∑ i ∈ W, ∑ _j ∈ V, w i := by simp [score, Finset.mul_sum, nsmul_eq_mul]
      _ ≤ ∑ _i ∈ W, ∑ j ∈ V, 2 * w j :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => comp i (sub hi) j hj
      _ = _ := by
        rw [← Finset.mul_sum]
        simp only [Finset.sum_const, count, nsmul_eq_mul, score]
        ring
  by_cases nonempty : V.Nonempty
  · have positive : 0 < (V.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr nonempty
    have scoreNonneg : 0 ≤ score V := Finset.sum_nonneg nn
    apply le_of_mul_le_mul_left _ positive
    change (V.card : ℝ) * (∑ W ∈ A, score W) ≤ (V.card : ℝ) * (4 * (t : ℝ)^2 * score V)
    calc
      _ = ∑ W ∈ A, (V.card : ℝ) * score W := Finset.mul_sum _ _ _
      _ ≤ ∑ _W ∈ A, 2 * (t : ℝ) * score V := Finset.sum_le_sum window
      _ = (A.card : ℝ) * (2 * (t : ℝ) * score V) := by simp [nsmul_eq_mul]
      _ ≤ (2 * (V.card : ℝ) * t) * (2 * (t : ℝ) * score V) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast cards) (by positivity)
      _ = _ := by ring
  · have emptyV := Finset.not_nonempty_iff_eq_empty.mp nonempty
    have emptyA : A = ∅ := Finset.card_eq_zero.mp (by simpa [emptyV] using cards)
    simp [emptyV, emptyA]

/-- Averaging over orientations bounds the total weight affected by bad
windows. Comparability controls the weight of each window, and a site
belonging to several bad windows is counted only once in `affected`. -/
theorem affected_weight {n : ℕ} (V : Family n) (A : Finset (Family n)) (v : Bool) (t : ℕ)
    (size : ∀ W ∈ A, W ⊆ V ∧ W.card = t) (cards : A.card ≤ 2 * V.card * t)
    (w : Fin n → ℝ) (nn : ∀ i ∈ V, 0 ≤ w i)
    (comp : ∀ i ∈ V, ∀ j ∈ V, w i ≤ 2 * w j) :
    (∑ b : Fin n → Bool, ∑ i ∈ affected A v b, w i) ≤
      ((Finset.univ : Finset (Fin n → Bool)).card : ℝ) *
        (4 * (t : ℝ)^2 * Real.exp (-(t : ℝ) / 8)) * (∑ i ∈ V, w i) := by
  let score (W : Family n) := ∑ i ∈ W, w i
  let total : ℝ := (Finset.univ : Finset (Fin n → Bool)).card
  let decay := Real.exp (-(t : ℝ) / 8)
  have multiplicity (W : Family n) (hW : W ∈ A) :
      ((Finset.univ : Finset (Fin n → Bool)).filter (fun b => bad v b W)).card ≤ decay * total := by
    simpa only [bad, decay, total, (size W hW).2] using orientation_tail n W v
  have estimate (W : Family n) (hW : W ∈ A) :
      (∑ b : Fin n → Bool, if bad v b W then score W else 0) ≤ (total * decay) * score W := by
    have nonnegative : 0 ≤ score W := Finset.sum_nonneg fun i hi => nn i ((size W hW).1 hi)
    rw [← Finset.sum_filter]
    have eq : (∑ _ ∈ (Finset.univ : Finset (Fin n → Bool)).filter (fun b => bad v b W), score W) =
        (((Finset.univ : Finset (Fin n → Bool)).filter (fun b => bad v b W)).card : ℝ) * score W := by
      simp [nsmul_eq_mul]
    rw [eq, mul_comm total decay]
    exact mul_le_mul_of_nonneg_right (multiplicity W hW) nonnegative
  have weightBound : (∑ W ∈ A, score W) ≤ 4 * (t : ℝ)^2 * score V :=
    sum_window_weights V A t size cards w nn comp
  have factor : 0 ≤ total * decay :=
    mul_nonneg (Nat.cast_nonneg _) (Real.exp_nonneg _)
  calc
    _ ≤ ∑ b : Fin n → Bool, ∑ W ∈ A.filter (bad v b), score W :=
      Finset.sum_le_sum fun b _ => window_union_weight_le _ w fun W hW i hi =>
        nn i ((size W (Finset.mem_filter.mp hW).1).1 hi)
    _ = ∑ W ∈ A, ∑ b : Fin n → Bool, if bad v b W then score W else 0 := by
      simp only [Finset.sum_filter]
      exact Finset.sum_comm
    _ ≤ ∑ W ∈ A, (total * decay) * score W := Finset.sum_le_sum estimate
    _ = (total * decay) * (∑ W ∈ A, score W) := (Finset.mul_sum _ _ _).symm
    _ ≤ (total * decay) * (4 * (t : ℝ)^2 * score V) := mul_le_mul_of_nonneg_left weightBound factor
    _ = _ := by change _ = total * (4 * (t : ℝ)^2 * decay) * score V; ring

end Lax610153Proofs
