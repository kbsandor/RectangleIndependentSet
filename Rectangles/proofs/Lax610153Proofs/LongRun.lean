import Lax610153.AxisWindows
import Mathlib.Data.Finset.Max

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.AxisWindows

private theorem key_prefix {n : ℕ} {U : Family n} {key : Fin n → ℝ} {t : ℕ}
    (inj : Set.InjOn key (U : Set (Fin n))) (fits : t ≤ U.card) :
    ∃ W ⊆ U, W.card = t ∧ ∀ i ∈ W, ∀ j ∈ U \ W, key i < key j := by
  induction t generalizing U with
  | zero => exact ⟨∅, Finset.empty_subset _, rfl, by simp⟩
  | succ t ih =>
    obtain ⟨i, hi, least⟩ := Finset.exists_min_image U key
      (Finset.card_pos.mp (by omega))
    have sub : U.erase i ⊆ U := Finset.erase_subset _ _
    have smaller : t ≤ (U.erase i).card := by rw [Finset.card_erase_of_mem hi]; omega
    obtain ⟨W, wsub, card, order⟩ := ih (inj.mono sub) smaller
    have outside : i ∉ W := fun h => (Finset.mem_erase.mp (wsub h)).1 rfl
    refine ⟨insert i W, Finset.insert_subset hi (wsub.trans sub),
      by rw [Finset.card_insert_of_notMem outside, card], ?_⟩
    intro j hj k hk
    obtain ⟨ku, kn⟩ := Finset.mem_sdiff.mp hk
    have ki : k ≠ i := fun eq => kn (Finset.mem_insert.mpr (Or.inl eq))
    rcases Finset.mem_insert.mp hj with rfl | jw
    · exact lt_of_le_of_ne (least k ku) (fun eq => ki (inj hi ku eq).symm)
    · exact order j jw k (Finset.mem_sdiff.mpr
        ⟨Finset.mem_erase.mpr ⟨ki,ku⟩, fun kw => kn (Finset.mem_insert_of_mem kw)⟩)

private theorem prefix_suffix_consecutive {n : ℕ} {A U W : Family n} {key : Fin n → ℝ}
    (run : consecutive A key U) (sub : W ⊆ U) (order : ∀ i ∈ W, ∀ j ∈ U \ W, key i < key j) :
    consecutive A key W ∧ consecutive A key (U \ W) := by
  refine ⟨⟨sub.trans run.1, ?_⟩, ⟨Finset.sdiff_subset.trans run.1, ?_⟩⟩
  · intro i hi j hj p hp left right
    have pu := run.2 i (sub hi) j (sub hj) p hp left right
    by_contra pw
    exact (order j hj p (Finset.mem_sdiff.mpr ⟨pu,pw⟩)).not_ge right
  · intro i hi j hj p hp left right
    have pu := run.2 i (Finset.sdiff_subset hi) j (Finset.sdiff_subset hj) p hp left right
    refine Finset.mem_sdiff.mpr ⟨pu, fun pw => ?_⟩
    exact (order p pw i hi).not_ge left

private theorem block_hits {n : ℕ} {A U K : Family n} {key : Fin n → ℝ} {t : ℕ}
    (positive : 0 < t) (inj : Set.InjOn key (U : Set (Fin n))) (run : consecutive A key U)
    (windows : ∀ W ⊆ U, consecutive A key W → W.card = t → t ≤ 4 * (W ∩ K).card) :
    U.card ≤ t + 4 * (U ∩ K).card := by
  revert inj run windows
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro inj run windows
    by_cases fits : t ≤ U.card
    · obtain ⟨W, sub, count, order⟩ := key_prefix inj fits
      let R := U \ W
      have tailSub : R ⊆ U := Finset.sdiff_subset
      have split := Finset.card_sdiff_add_card_eq_card sub
      have strict : R ⊂ U := by
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨tailSub, fun eq => ?_⟩
        rw [← count] at positive
        change R.card + W.card = U.card at split
        rw [eq] at split
        omega
      obtain ⟨headRun, tailRun⟩ := prefix_suffix_consecutive run sub order
      have head := windows W sub headRun count
      have tail := ih R strict (inj.mono tailSub) tailRun
        (fun V subset => windows V (subset.trans tailSub))
      have elements : (U ∩ K) \ (W ∩ K) = R ∩ K := by
        ext i
        simp only [R, Finset.mem_sdiff, Finset.mem_inter]
        tauto
      have both : (U ∩ K).card = (R ∩ K).card + (W ∩ K).card := by
        rw [← elements]
        exact (Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_inter sub (Finset.Subset.refl _))).symm
      change R.card + W.card = U.card at split
      omega
    · omega

/-- A long consecutive run contains many designated hits even after one
exception is removed. Disjoint size-`t` blocks pay their own hits. -/
theorem long_run {n : ℕ} {A U E H : Family n} {key : Fin n → ℝ} {t : ℕ}
    (ht : 8 ≤ t) (inj : Set.InjOn key (U : Set (Fin n))) (run : consecutive A key U)
    (long : 4*t ≤ U.card) (hit : (U ∩ H).card ≤ 1)
    (windows : ∀ W ⊆ U, consecutive A key W → W.card = t → t ≤ 4 * (W ∩ (E ∪ H)).card) :
    U.card ≤ 8 * (U ∩ E).card := by
  have blocks := block_hits (by omega : 0 < t) inj run windows
  have charge : (U ∩ (E ∪ H)).card ≤ (U ∩ E).card + (U ∩ H).card := by
    rw [Finset.inter_union_distrib_left]
    exact Finset.card_union_le _ _
  omega

end Lax610153Proofs
