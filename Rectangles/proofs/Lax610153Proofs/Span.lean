import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.IntermediateValue

namespace Lax610153Proofs

/-- A closed wall that is locally open along an open side and meets that side covers
the entire side, including its endpoints. -/
theorem side_spans {W : Set (ℝ × ℝ)} (hw : IsClosed W) {a b x : ℝ}
    (hne : ∃ t ∈ Set.Ioo a b, (x, t) ∈ W)
    (hloc : ∀ t ∈ Set.Ioo a b, (x, t) ∈ W →
      ∃ l r : ℝ, l < t ∧ t < r ∧ ∀ u ∈ Set.Ioo l r, (x, u) ∈ W) :
    ∀ t ∈ Set.Icc a b, (x, t) ∈ W := by
  let slice : Set ℝ := (fun t : ℝ => (x, t)) ⁻¹' W
  have hclosed : IsClosed slice := hw.preimage (Continuous.prodMk_right x)
  have hinterior : ∀ t ∈ Set.Ioo a b, t ∈ slice → t ∈ interior slice := by
    intro t ht hs
    obtain ⟨l, r, hlt, htr, hinterval⟩ := hloc t ht hs
    have hsubset : Set.Ioo l r ⊆ slice := fun u hu => hinterval u hu
    exact isOpen_Ioo.subset_interior_iff.mpr hsubset ⟨hlt, htr⟩
  obtain ⟨t₀, ht₀, hw₀⟩ := hne
  have hopen : Set.Ioo a b ⊆ interior slice := by
    apply isPreconnected_Ioo.subset_of_closure_inter_subset isOpen_interior
    · exact ⟨t₀, ht₀, hinterior t₀ ht₀ hw₀⟩
    · intro t ht
      exact hinterior t ht.2 (closure_minimal interior_subset hclosed ht.1)
  have hclosure : closure (Set.Ioo a b) ⊆ slice :=
    closure_minimal (hopen.trans interior_subset) hclosed
  rw [closure_Ioo (ne_of_lt (lt_trans ht₀.1 ht₀.2))] at hclosure
  intro t ht
  exact hclosure ht

end Lax610153Proofs
