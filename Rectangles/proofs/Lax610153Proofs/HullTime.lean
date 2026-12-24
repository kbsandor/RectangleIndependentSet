import Lax610153.Copies
import Lax610153Proofs.ClockLaws
import Lax610153Proofs.LinearPieces

namespace Lax610153Proofs
open Lax610153.Schedules Lax610153.Transfer

private theorem clock_interval {f : ℝ → ℝ} (hf : Clock f) {l r : ℝ} (lr : l ≤ r) :
    ∃ a b, a ≤ b ∧ f '' Set.Icc l r = Set.Icc a b := by
  rcases hf.mono with inc | dec
  · exact ⟨f l, f r, inc.monotone lr,
      hf.cont.continuousOn.image_Icc_of_monotoneOn lr (inc.monotone.monotoneOn _)⟩
  · exact ⟨f r, f l, dec.antitone lr,
      hf.cont.continuousOn.image_Icc_of_antitoneOn lr (dec.antitone.antitoneOn _)⟩

theorem hull_time {S H : Set ℝ} {f g : ℝ → ℝ} (hf : Clock f) (hg : Clock g)
    (h : Hull S H) :
    ∃ k : ℝ → ℝ, Clock k ∧ piecewise k ∧ (∀ t, k (f t) = g t) ∧
      Set.BijOn k (f '' H) (g '' H) ∧
      (H = ∅ ∨ ∃ a b c d : ℝ, a ≤ b ∧ c ≤ d ∧ f '' H = Set.Icc a b ∧
        g '' H = Set.Icc c d) := by
  let k := fun x => g (Function.invFun f x)
  have hk : Clock k := clock_comp (clock_inv hf) hg
  have reads (t : ℝ) : k (f t) = g t :=
    congrArg g (Function.leftInverse_invFun hf.bij.1 t)
  have bij : Set.BijOn k (f '' H) (g '' H) := by
    refine ⟨?_, hk.bij.1.injOn, ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨t, ht, (reads t).symm⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨f t, ⟨t, ht, rfl⟩, reads t⟩
  refine ⟨k, hk, affine_pieces hk.cont hk.affine, reads, bij, ?_⟩
  rcases h.2 with empty | ⟨l, _, r, _, lr, rfl⟩
  · exact Or.inl empty
  · obtain ⟨a, b, hab, hF⟩ := clock_interval hf lr
    obtain ⟨c, d, hcd, hG⟩ := clock_interval hg lr
    exact Or.inr ⟨a, b, c, d, hab, hcd, hF, hG⟩

theorem clock_continuous_inverse {f : ℝ → ℝ} (hf : Clock f) :
    Continuous (Function.invFun f) ∧ piecewise (Function.invFun f) := by
  have inv := clock_inv hf
  exact ⟨inv.cont, affine_pieces inv.cont inv.affine⟩

end Lax610153Proofs
