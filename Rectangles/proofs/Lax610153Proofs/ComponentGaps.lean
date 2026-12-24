import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.IntermediateValue

namespace Lax610153Proofs

/-- The projections of the connected components of a horizontal slice
cover its horizontal coordinates by order-connected sets. -/
theorem slice_components (O : Set (ℝ × ℝ)) (a b c : ℝ) (k : ℕ)
    (hk : ∃ C : Finset (Set (ℝ × ℝ)), C.card ≤ k ∧
      ∀ p ∈ O ∩ (Set.Icc a b ×ˢ ({c} : Set ℝ)),
        connectedComponentIn (O ∩ (Set.Icc a b ×ˢ ({c} : Set ℝ))) p ∈ C) :
    ∃ B : Finset (Set ℝ), B.card ≤ k ∧ (∀ K ∈ B, K.OrdConnected) ∧
      (∀ z, (z ∈ Set.Icc a b ∧ (z, c) ∈ O) ↔ ∃ K ∈ B, z ∈ K) := by
  classical
  obtain ⟨C, hcard, hcover⟩ := hk
  let slice := O ∩ (Set.Icc a b ×ˢ ({c} : Set ℝ))
  let realized := C.filter (fun T => ∃ p ∈ slice, connectedComponentIn slice p = T)
  let project (T : Set (ℝ × ℝ)) : Set ℝ := Prod.fst '' T
  let B := realized.image project
  have mem_projected {K : Set ℝ} (hK : K ∈ B) :
      ∃ p ∈ slice, project (connectedComponentIn slice p) = K := by
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hK
    obtain ⟨p, hp, rfl⟩ := (Finset.mem_filter.mp hT).2
    exact ⟨p, hp, rfl⟩
  have hrealized : realized.card ≤ C.card := Finset.card_filter_le _ _
  refine ⟨B, Finset.card_image_le.trans (hrealized.trans hcard), ?_, ?_⟩
  · intro K hK
    obtain ⟨p, _, rfl⟩ := mem_projected hK
    have hcomponent : IsPreconnected (connectedComponentIn slice p) :=
      isPreconnected_connectedComponentIn
    exact (hcomponent.image Prod.fst continuous_fst.continuousOn).ordConnected
  · intro z
    constructor
    · rintro ⟨hz, hzO⟩
      have hzSlice : (z, c) ∈ slice := ⟨hzO, hz, Set.mem_singleton c⟩
      let T := connectedComponentIn slice (z, c)
      have hT : T ∈ realized := Finset.mem_filter.mpr ⟨hcover _ hzSlice, (z, c), hzSlice, rfl⟩
      exact ⟨project T, Finset.mem_image_of_mem project hT, (z, c),
        mem_connectedComponentIn hzSlice, rfl⟩
    · rintro ⟨K, hK, hzK⟩
      obtain ⟨p, _, rfl⟩ := mem_projected hK
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := hzK
      have hxySlice := connectedComponentIn_subset slice p hxy
      have hy : y = c := Set.mem_singleton_iff.mp hxySlice.2.2
      subst y
      exact ⟨hxySlice.2.1, hxySlice.1⟩

/-- Outside a finite union of order-connected sets, equal colors certify an empty gap. -/
theorem gap_colors {Z : Set ℝ} (B : Finset (Set ℝ))
    (hc : ∀ K ∈ B, K.OrdConnected) (hb : ∀ z, z ∈ Z ↔ ∃ K ∈ B, z ∈ K) :
    ∃ color : ℝ → Fin (B.card + 1), ∀ x y : ℝ, x ∉ Z → y ∉ Z →
      color x = color y → ∀ z ∈ Set.Ioo x y, z ∉ Z := by
  classical
  let below (x : ℝ) := B.filter (fun K => ∃ t ∈ K, t < x)
  let color (x : ℝ) : Fin (B.card + 1) :=
    ⟨(below x).card, Nat.lt_succ_of_le (Finset.card_le_card (Finset.filter_subset _ _))⟩
  refine ⟨color, ?_⟩
  intro x y hx _ hcolor z hz hzZ
  obtain ⟨K, hKB, hzK⟩ := (hb z).1 hzZ
  have hsubset : below x ⊆ below y := by
    intro J hJ
    obtain ⟨hJB, t, htJ, htx⟩ := Finset.mem_filter.mp hJ
    exact Finset.mem_filter.mpr ⟨hJB, t, htJ, htx.trans (hz.1.trans hz.2)⟩
  have hnew : K ∈ below y := Finset.mem_filter.mpr ⟨hKB, z, hzK, hz.2⟩
  have hold : K ∉ below x := by
    intro hK
    obtain ⟨_, t, htK, htx⟩ := Finset.mem_filter.mp hK
    have hxK : x ∈ K := (hc K hKB).out htK hzK ⟨htx.le, hz.1.le⟩
    exact hx ((hb x).2 ⟨K, hKB, hxK⟩)
  have hstrict : below x ⊂ below y :=
    (Finset.ssubset_iff_of_subset hsubset).2 ⟨K, hnew, hold⟩
  exact (ne_of_lt (Finset.card_lt_card hstrict)) (congrArg Fin.val hcolor)

theorem color_bound {ι : Type} (A : Finset ι) (x : ι → ℝ) {m n : ℕ} (f : ℝ → Fin m)
    (h : ∀ i ∈ A, ∀ j ∈ A, f (x i) = f (x j) →
      (A.filter (fun t => x i ≤ x t ∧ x t ≤ x j)).card ≤ n) : A.card ≤ m * n := by
  rw [Nat.mul_comm m n, ← Finset.card_fin m]
  apply Finset.card_le_mul_card_image_of_maps_to (f := fun i => f (x i))
    (fun _ _ => Finset.mem_univ _) n
  intro c _
  let S := A.filter (fun i => f (x i) = c)
  change S.card ≤ n
  by_cases hs : S.Nonempty
  · obtain ⟨i, hi, hmin⟩ := S.exists_min_image x hs
    obtain ⟨j, hj, hmax⟩ := S.exists_max_image x hs
    have hi' := Finset.mem_filter.mp hi
    have hj' := Finset.mem_filter.mp hj
    calc
      S.card ≤ (A.filter (fun t => x i ≤ x t ∧ x t ≤ x j)).card := by
        apply Finset.card_le_card
        intro t ht
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1, hmin t ht, hmax t ht⟩
      _ ≤ n := h i hi'.1 j hj'.1 (hi'.2.trans hj'.2.symm)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

end Lax610153Proofs
