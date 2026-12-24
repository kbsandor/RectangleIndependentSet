import Mathlib.Order.Interval.Set.OrderIso
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.MonotoneContinuity

namespace Lax610153Proofs

/-- Transport along a common physical coordinate, regardless of the
orientation of the two copies. -/
theorem time_copy_bij {f g : ℝ → ℝ} (hf : Function.Bijective f) (hg : Function.Bijective g)
    (S : Set ℝ) :
    Set.BijOn (fun t => Function.invFun g (f t)) (f ⁻¹' S) (g ⁻¹' S) ∧
      (∀ t, g (Function.invFun g (f t)) = f t) := by
  have right := Function.rightInverse_invFun hg.2
  refine ⟨⟨?_, ?_, ?_⟩, fun t => right (f t)⟩
  · intro t ht
    change f t ∈ S at ht
    change g (Function.invFun g (f t)) ∈ S
    rwa [right]
  · intro a _ b _ eq
    apply hf.1
    exact (right (f a)).symm.trans ((congrArg g eq).trans (right (f b)))
  · intro b hb
    obtain ⟨a, ha⟩ := hf.2 (g b)
    refine ⟨a, ?_, ?_⟩
    · change f a ∈ S
      rwa [ha]
    · change Function.invFun g (f a) = b
      rw [ha]
      exact Function.leftInverse_invFun hg.1 b

theorem time_copy (f g : ℝ ≃o ℝ) (l r : ℝ) :
    Set.BijOn (fun t => g.symm (f t))
        (Set.Icc (f.symm l) (f.symm r)) (Set.Icc (g.symm l) (g.symm r)) ∧
      (∀ t, g (g.symm (f t)) = f t) ∧
      StrictMono (fun t => g.symm (f t)) ∧ Continuous (fun t => g.symm (f t)) := by
  have inv (p : ℝ) : Function.invFun (⇑g) p = g.symm p := by
    apply g.injective
    rw [Function.rightInverse_invFun g.surjective p, g.apply_symm_apply p]
  have bij := (time_copy_bij f.bijective g.bijective (Set.Icc l r)).1
  rw [f.preimage_Icc, g.preimage_Icc] at bij
  refine ⟨?_, fun t => g.apply_symm_apply (f t),
    g.symm.strictMono.comp f.strictMono, g.symm.continuous.comp f.continuous⟩
  simpa only [inv] using bij

theorem sweep_iso (f : ℝ → ℝ) (inc : StrictMono f) (onto : Function.Surjective f) :
    ∃ g : ℝ ≃o ℝ, (∀ t, g t = f t) ∧ Continuous g ∧ Continuous g.symm := by
  let g := OrderIso.ofSurjective (OrderEmbedding.ofStrictMono f inc) onto
  exact ⟨g, fun _ => rfl, g.continuous, g.symm.continuous⟩

end Lax610153Proofs
