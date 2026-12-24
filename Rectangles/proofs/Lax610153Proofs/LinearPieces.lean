import Lax610153.Schedules
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.DenselyOrdered

namespace Lax610153Proofs
open Lax610153.Schedules

theorem affine_pieces {f : ℝ → ℝ} (cont : Continuous f) (fin : formulas f) : piecewise f := by
  classical
  obtain ⟨S, active⟩ := fin
  let value (p : ℝ × ℝ) (x : ℝ) := p.1 * x + p.2
  have value_cont (p : ℝ × ℝ) : Continuous (value p) :=
    (continuous_const.mul continuous_id).add continuous_const
  let crossing (pq : (ℝ × ℝ) × (ℝ × ℝ)) :=
    (pq.1.2 - pq.2.2) / (pq.2.1 - pq.1.1)
  let K := (S ×ˢ S).image crossing
  refine ⟨K, ?_⟩
  intro l r lr noCross
  have unique {x : ℝ} (hx : x ∈ Set.Ioo l r) {p q : ℝ × ℝ}
      (hp : p ∈ S) (hq : q ∈ S) (eq : value p x = value q x) : p = q := by
    by_cases slope : p.1 = q.1
    · apply Prod.ext slope
      dsimp [value] at eq
      rw [slope] at eq
      linarith
    · exfalso
      apply noCross x hx
      refine Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, ?_⟩
      change (p.2 - q.2) / (q.1 - p.1) = x
      apply (div_eq_iff (sub_ne_zero.mpr (Ne.symm slope))).mpr
      dsimp [value] at eq
      nlinarith
  obtain ⟨x, hx⟩ := Set.nonempty_Ioo.mpr lr
  obtain ⟨p, hp, slope, hxp⟩ := active x
  let U := {y | f y = value p y}
  let V := ⋃ q ∈ S.erase p, {y | f y = value q y}
  have closedU : IsClosed U := isClosed_eq cont (value_cont p)
  have closedV : IsClosed V := isClosed_biUnion_finset (fun q _ => isClosed_eq cont (value_cont q))
  have cover : Set.Ioo l r ⊆ U ∪ V := by
    intro y _
    obtain ⟨q, hq, _, eq⟩ := active y
    by_cases same : q = p
    · subst q
      exact Or.inl eq
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨q, Finset.mem_erase.mpr ⟨same, hq⟩, eq⟩)
  have fixed : Set.EqOn f (value p) (Set.Ioo l r) := by
    intro y hy
    by_contra h
    have hyV : y ∈ V := (cover hy).resolve_left h
    obtain ⟨z, hz, hzU, hzV⟩ := isPreconnected_closed_iff.mp isPreconnected_Ioo
      U V closedU closedV cover ⟨x, hx, hxp⟩ ⟨y, hy, hyV⟩
    obtain ⟨q, hq, eq⟩ := Set.mem_iUnion₂.mp hzV
    obtain ⟨different, member⟩ := Finset.mem_erase.mp hq
    exact different (unique hz hp member (hzU.symm.trans eq)).symm
  have endpoint := fixed.closure cont (value_cont p)
  rw [closure_Ioo lr.ne] at endpoint
  exact ⟨p.1, p.2, slope, endpoint⟩

end Lax610153Proofs
