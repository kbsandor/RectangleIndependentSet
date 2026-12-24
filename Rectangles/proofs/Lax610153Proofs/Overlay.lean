import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Pairwise.Basic
import Mathlib.Order.Interval.Set.Basic

namespace Lax610153Proofs

private theorem interval_index_eq {ι : Type} {S : Set ι} {l r : ι → ℝ}
    (hS : S.PairwiseDisjoint (fun i => Set.Ioo (l i) (r i))) {i j : ι}
    (hi : i ∈ S) (hj : j ∈ S) {x : ℝ}
    (hli : l i ≤ x) (hri : x < r i) (hlj : l j ≤ x) (hrj : x < r j) : i = j := by
  by_contra hne
  obtain ⟨y, hxy, hy⟩ := exists_between (lt_min hri hrj)
  exact Set.disjoint_left.mp (hS hi hj hne)
    ⟨hli.trans_lt hxy, hy.trans_le (min_le_left _ _)⟩
    ⟨hlj.trans_lt hxy, hy.trans_le (min_le_right _ _)⟩

/-- Each overlap is charged to the interval with the later left endpoint.
Equal left endpoints are charged to the interval from `A`. -/
theorem port_overlay {ι κ : Type} (A : Finset ι) (B : Finset κ) (l r : ι → ℝ)
    (u v : κ → ℝ) (ha : (A : Set ι).PairwiseDisjoint (fun i => Set.Ioo (l i) (r i)))
    (hb : (B : Set κ).PairwiseDisjoint (fun j => Set.Ioo (u j) (v j))) :
    ((A ×ˢ B).filter (fun p => max (l p.1) (u p.2) < min (r p.1) (v p.2))).card ≤
      A.card + B.card := by
  let overlaps := (A ×ˢ B).filter fun p => max (l p.1) (u p.2) < min (r p.1) (v p.2)
  let charge (p : ι × κ) : ι ⊕ κ := if u p.2 ≤ l p.1 then Sum.inl p.1 else Sum.inr p.2
  have unpack {p : ι × κ} (hp : p ∈ (overlaps : Set (ι × κ))) :
      p.1 ∈ A ∧ p.2 ∈ B ∧ max (l p.1) (u p.2) < min (r p.1) (v p.2) := by
    obtain ⟨hmem, hoverlap⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
    exact ⟨(Finset.mem_product.mp hmem).1, (Finset.mem_product.mp hmem).2, hoverlap⟩
  change overlaps.card ≤ A.card + B.card
  rw [← Finset.card_disjSum]
  apply Finset.card_le_card_of_injOn charge
  · intro p hp
    obtain ⟨hA, hB, _⟩ := unpack hp
    by_cases h : u p.2 ≤ l p.1
    · exact Finset.mem_coe.mpr (by simpa [charge, h] using hA)
    · exact Finset.mem_coe.mpr (by simpa [charge, h] using hB)
  · intro p hp q hq heq
    obtain ⟨hpA, hpB, hpOverlap⟩ := unpack hp
    obtain ⟨hqA, hqB, hqOverlap⟩ := unpack hq
    by_cases hpu : u p.2 ≤ l p.1 <;> by_cases hqu : u q.2 ≤ l q.1
    · have hi : p.1 = q.1 := Sum.inl.inj (by simpa only [charge, hpu, hqu, if_true] using heq)
      have hleft {z : ι × κ} (hz : max (l z.1) (u z.2) < min (r z.1) (v z.2)) :
          l z.1 < v z.2 :=
        (le_max_left _ _).trans_lt (hz.trans_le (min_le_right _ _))
      have hj := interval_index_eq hb hpB hqB hpu (hleft hpOverlap)
        (hi ▸ hqu) (hi ▸ hleft hqOverlap)
      exact Prod.ext hi hj
    · simp [charge, hpu, hqu] at heq
    · simp [charge, hpu, hqu] at heq
    · have hj : p.2 = q.2 := Sum.inr.inj (by simpa only [charge, hpu, hqu, if_false] using heq)
      have hright {z : ι × κ} (hz : max (l z.1) (u z.2) < min (r z.1) (v z.2)) :
          u z.2 < r z.1 :=
        (le_max_right _ _).trans_lt (hz.trans_le (min_le_left _ _))
      have hi := interval_index_eq ha hpA hqA (le_of_not_ge hpu) (hright hpOverlap)
        (hj ▸ le_of_not_ge hqu) (hj ▸ hright hqOverlap)
      exact Prod.ext hi hj

end Lax610153Proofs
