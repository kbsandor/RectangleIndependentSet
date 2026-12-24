import Lax610153Proofs.MergeArms
import Lax610153Proofs.Interpolate
import Mathlib.Topology.Order.MonotoneContinuity

namespace Lax610153Proofs

/-- In coordinates with the ports below and to the left, put X(s) = s and
Y(s) = f s.  A bottom arm has been passed in height at its X-event and
a left arm in width at its Y-event.  No two opposite events coincide.
The final clause records a finite collection of positive affine formulas. -/
theorem sweep_order {ι κ : Type} (A : Finset ι) (B : Finset κ) (x u : ι → ℝ) (y v : κ → ℝ)
    {l r b t : ℝ} (lr : l < r) (bt : b < t)
    (hx : ∀ i ∈ A, x i ∈ Set.Ioo l r ∧ u i < t)
    (hy : ∀ j ∈ B, y j ∈ Set.Ioo b t ∧ v j < r)
    (ix : Set.InjOn x A) (iy : Set.InjOn y B)
    (sep : ∀ i ∈ A, ∀ j ∈ B, u i < y j ∨ v j < x i) :
    ∃ f : ℝ → ℝ, StrictMono f ∧ Function.Surjective f ∧ Continuous f ∧
      (∀ i ∈ A, u i < f (x i)) ∧ (∀ j ∈ B, f (v j) < y j) ∧
      (∀ i ∈ A, ∀ j ∈ B, f (x i) ≠ y j) ∧
      ∃ S : Finset (ℝ × ℝ), ∀ s : ℝ, ∃ p ∈ S, 0 < p.1 ∧ f s = p.1 * s + p.2 := by
  obtain ⟨P,_,ord,ax,ay,distinct,_⟩ := merge_arms A B x u y v lr bt hx hy ix iy sep
  obtain ⟨f,mon,onto,fit,pieces⟩ := interpolate_events P ord
  refine ⟨f,mon,onto,mon.monotone.continuous_of_surjective onto,?_,?_,?_,pieces⟩
  · intro i hi
    obtain ⟨p,hp,eq,h⟩ := ax i hi
    rwa [← eq, fit p hp]
  · intro j hj
    obtain ⟨p,hp,eq,h⟩ := ay j hj
    rw [← eq, ← fit p hp]
    exact mon h
  · intro i hi j hj same
    obtain ⟨p,hp,eq,_⟩ := ax i hi
    rw [← eq, fit p hp] at same
    have he : p = (x i, y j) := Prod.ext eq same
    exact distinct i hi j hj (he ▸ hp)

end Lax610153Proofs
