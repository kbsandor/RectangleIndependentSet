import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact

namespace Lax610153Proofs

/-- A compact horizontal spine avoiding a closed set has a common vertical neighborhood. -/
theorem spine_tube {O : Set (ℝ × ℝ)} (hO : IsClosed O) {l r c : ℝ}
    (h : ∀ x ∈ Set.Icc l r, (x, c) ∉ O) :
    ∃ V : Set ℝ, IsOpen V ∧ c ∈ V ∧ ∀ y ∈ V, ∀ x ∈ Set.Icc l r, (x, y) ∉ O := by
  have clear : Set.Icc l r ×ˢ ({c} : Set ℝ) ⊆ Oᶜ := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have hyc : y = c := Set.mem_singleton_iff.mp hy
    subst y
    exact h x hx
  obtain ⟨U, V, _, hV, hU, hcV, hUV⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hO.isOpen_compl clear
  exact ⟨V, hV, hcV (Set.mem_singleton c), fun y hy x hx => hUV ⟨hU hx, hy⟩⟩

/-- Move a level to a prescribed side inside an open set while preserving all strict comparisons. -/
theorem perturb_level {U : Set ℝ} (ho : IsOpen U) {c : ℝ} (hc : c ∈ U)
    {F : Set ℝ} (hf : F.Finite) (left : Prop) :
    ∃ y ∈ U, y ∉ F ∧ (left → y < c) ∧ (¬left → c < y) ∧
      ∀ z ∈ F, (z < c → z < y) ∧ (c < z → y < z) := by
  let V := U ∩ (⋂ z ∈ {z ∈ F | z < c}, Set.Ioi z) ∩ (⋂ z ∈ {z ∈ F | c < z}, Set.Iio z)
  have hOpen : IsOpen V :=
    (ho.inter ((hf.sep fun z => z < c).isOpen_biInter fun _ _ => isOpen_Ioi)).inter
      ((hf.sep fun z => c < z).isOpen_biInter fun _ _ => isOpen_Iio)
  have hcV : c ∈ V :=
    ⟨⟨hc, Set.mem_iInter₂.mpr fun _ hz => hz.2⟩, Set.mem_iInter₂.mpr fun _ hz => hz.2⟩
  obtain ⟨lo, hi, hBounds, hInterval⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (hOpen.mem_nhds hcV)
  have hSide : ∃ y ∈ V, (left → y < c) ∧ (¬left → c < y) ∧ y ≠ c := by
    by_cases h : left
    · obtain ⟨y, hlo, hlt⟩ := exists_between hBounds.1
      exact ⟨y, hInterval ⟨hlo, hlt.trans hBounds.2⟩, fun _ => hlt,
        fun hn => (hn h).elim, ne_of_lt hlt⟩
    · obtain ⟨y, hgt, hhi⟩ := exists_between hBounds.2
      exact ⟨y, hInterval ⟨hBounds.1.trans hgt, hhi⟩, fun hp => (h hp).elim,
        fun _ => hgt, ne_of_gt hgt⟩
  obtain ⟨y, hy, hLeft, hRight, hne⟩ := hSide
  have hCompare (z : ℝ) (hz : z ∈ F) : (z < c → z < y) ∧ (c < z → y < z) :=
    ⟨fun h => Set.mem_iInter₂.mp hy.1.2 z ⟨hz, h⟩,
      fun h => Set.mem_iInter₂.mp hy.2 z ⟨hz, h⟩⟩
  refine ⟨y, hy.1.1, ?_, hLeft, hRight, hCompare⟩
  intro hyF
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact lt_irrefl y ((hCompare y hyF).1 hlt)
  · exact lt_irrefl y ((hCompare y hyF).2 hgt)

end Lax610153Proofs
