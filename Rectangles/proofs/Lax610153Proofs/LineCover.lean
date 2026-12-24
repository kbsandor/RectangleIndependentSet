import Lax610153.Tiling
import Lax610153Proofs.Rays
import Mathlib.Topology.Order.IntermediateValue

namespace Lax610153Proofs

open Lax610153.Tiling Lax610153.Extensions Lax610153.Spines
open Lax610153.Regions Lax610153.Definitions Lax610153.Ranking

theorem line_cover {s : Segment} {K : Region} (hk : IsClosed K) {X : Set ℝ} (hx : X.Finite)
    (cover : ∀ x ∈ Set.Icc s.lo s.hi, along s x ∈ K ∨ x ∈ X) : points s ⊆ K := by
  have hcont : Continuous (along s) := by
    cases h : s.vertical
    · rw [show along s = (fun x : ℝ => (x, s.level)) from by funext x; simp [along, h]]
      exact Continuous.prodMk_left s.level
    · rw [show along s = (fun y : ℝ => (s.level, y)) from by funext y; simp [along, h]]
      exact Continuous.prodMk_right s.level
  have hclosed : IsClosed (along s ⁻¹' K) := hk.preimage hcont
  have hrest : Set.Ioo s.lo s.hi \ X ⊆ along s ⁻¹' K :=
    fun x h => (cover x ⟨h.1.1.le, h.1.2.le⟩).resolve_right h.2
  have hdense : Dense Xᶜ := by
    simpa [Set.sdiff_eq] using (dense_univ.sdiff_finite hx)
  have hopen : Set.Ioo s.lo s.hi ⊆ along s ⁻¹' K :=
    (hdense.open_subset_closure_inter isOpen_Ioo).trans (closure_minimal hrest hclosed)
  have hfull := closure_minimal hopen hclosed
  rw [closure_Ioo s.length_pos.ne] at hfull
  intro p hp
  obtain ⟨x, hxi, rfl⟩ := on_rod hp
  exact hfull hxi

theorem contact_connected (s t : Segment) : IsPreconnected (points s ∩ points t) := by
  cases hs : s.vertical <;> cases ht : t.vertical <;>
    simp only [points, trace, hs, ht, Bool.false_eq_true, if_false, if_true, ← Set.Icc_self,
      Set.prod_inter_prod, Set.Icc_inter_Icc] <;>
    exact isPreconnected_Icc.prod isPreconnected_Icc

end Lax610153Proofs
