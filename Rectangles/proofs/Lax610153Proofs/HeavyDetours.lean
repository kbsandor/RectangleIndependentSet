import Lax610153.Definitions
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

namespace Lax610153Proofs
open Lax610153.Definitions
open scoped BigOperators

private theorem heavy_detours_full {n : ℕ} (U : Family n) (w : Fin n → ℚ)
    (nn : ∀ i ∈ U, 0 ≤ w i) (q : ℕ) :
    ∃ D ⊆ U, D.card = min q U.card ∧ ∃ m : ℚ, 0 ≤ m ∧
      (∀ i ∈ U \ D, w i ≤ m) ∧ (∀ i ∈ D, m ≤ w i) ∧
      (q : ℚ)*m ≤ ∑ i ∈ U, w i ∧ (m = 0 ∨ ∃ i ∈ U, w i = m) := by
  induction q generalizing U with
  | zero =>
    by_cases any : U.Nonempty
    · obtain ⟨j,hj,largest⟩ := U.exists_max_image w any
      refine ⟨∅,Finset.empty_subset _,by simp,w j,nn j hj,?_,by simp,?_,Or.inr ⟨j,hj,rfl⟩⟩
      · intro i hi
        exact largest i (Finset.mem_sdiff.mp hi).1
      · simpa using Finset.sum_nonneg nn
    · have empty := Finset.not_nonempty_iff_eq_empty.mp any
      subst U
      exact ⟨∅,Finset.Subset.rfl,by simp,0,by simp⟩
  | succ q ih =>
    by_cases any : U.Nonempty
    · obtain ⟨j,hj,largest⟩ := U.exists_max_image w any
      let V := U.erase j
      have sub : V ⊆ U := Finset.erase_subset _ _
      obtain ⟨D,inV,count,m,nonneg,left,right,cost,attained⟩ := ih V (fun i hi => nn i (sub hi))
      have mAtJ : m ≤ w j := by
        rcases attained with rfl | ⟨i,hi,eq⟩
        · exact nn j hj
        · exact eq ▸ largest i (sub hi)
      have jOut : j ∉ D := fun hit => Finset.notMem_erase j U (inV hit)
      refine ⟨insert j D,Finset.insert_subset hj (inV.trans sub),?_,m,nonneg,?_,?_,?_,?_⟩
      · have size : V.card + 1 = U.card := Finset.card_erase_add_one hj
        rw [Finset.card_insert_of_notMem jOut,count,← size]
        omega
      · intro i hi
        obtain ⟨hi,away⟩ := Finset.mem_sdiff.mp hi
        have ne : i ≠ j := fun e => away (Finset.mem_insert.mpr (Or.inl e))
        have no : i ∉ D := fun hit => away (Finset.mem_insert.mpr (Or.inr hit))
        exact left i (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨ne,hi⟩,no⟩)
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact mAtJ
        · exact right i hi
      · rw [Nat.cast_succ,add_mul,one_mul]
        exact (add_le_add cost mAtJ).trans_eq (Finset.sum_erase_add _ _ hj)
      · exact attained.imp id (fun ⟨i,hi,eq⟩ => ⟨i,sub hi,eq⟩)
    · have empty := Finset.not_nonempty_iff_eq_empty.mp any
      subst U
      exact ⟨∅,Finset.Subset.rfl,by simp,0,by simp⟩

/-- Select the heaviest `q` detours, or all detours if there are fewer.
The threshold dominates the weight of every remaining detour. -/
theorem heavy_detours {n : ℕ} (U : Family n) (w : Fin n → ℚ)
    (nn : ∀ i ∈ U, 0 ≤ w i) (q : ℕ) :
    ∃ D ⊆ U, D.card ≤ q ∧ ∃ m : ℚ, 0 ≤ m ∧
      (∀ i ∈ U \ D, w i ≤ m) ∧ (∀ i ∈ D, m ≤ w i) ∧
      (q : ℚ)*m ≤ ∑ i ∈ U, w i := by
  obtain ⟨D,sub,count,m,nonneg,left,right,cost,_⟩ := heavy_detours_full U w nn q
  exact ⟨D,sub,count.le.trans (min_le_left _ _),m,nonneg,left,right,cost⟩

/-- Hitting at least one eighth of a comparable class captures at
least one sixteenth of its total weight. -/
theorem long_weight {n : ℕ} (V E : Family n) (w : Fin n → ℚ)
    (nn : ∀ i ∈ V, 0 ≤ w i) (comp : ∀ i ∈ V, ∀ j ∈ V, w i ≤ 2 * w j)
    (many : V.card ≤ 8 * (V ∩ E).card) :
    ∑ i ∈ V, w i ≤ 16 * ∑ i ∈ V ∩ E, w i := by
  let H := V ∩ E
  by_cases someHit : H.Nonempty
  · obtain ⟨j,hj,lightest⟩ := H.exists_min_image w someHit
    have jV := (Finset.mem_inter.mp hj).1
    have cards : (V.card : ℚ) ≤ 8 * (H.card : ℚ) := by exact_mod_cast many
    calc
      ∑ i ∈ V, w i ≤ ∑ _i ∈ V, 2*w j := Finset.sum_le_sum (fun i hi => comp i hi j jV)
      _ = (V.card : ℚ)*(2*w j) := by simp [nsmul_eq_mul]
      _ ≤ (8*(H.card : ℚ))*(2*w j) :=
        mul_le_mul_of_nonneg_right cards (mul_nonneg (by norm_num) (nn j jV))
      _ = 16*((H.card : ℚ)*w j) := by ring
      _ = 16*∑ _i ∈ H, w j := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => lightest i hi) (by norm_num)
  · have empty := Finset.not_nonempty_iff_eq_empty.mp someHit
    have no : V = ∅ := by
      change V.card ≤ 8*H.card at many
      simpa [empty] using many
    simp [no]

end Lax610153Proofs
