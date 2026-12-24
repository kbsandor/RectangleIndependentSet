import Lax610153Proofs.ReadArcs

namespace Lax610153Proofs
open Lax610153.Schedules Lax610153.Intervals

private theorem pull_clock_image {f : ℝ → ℝ} {D : Set ℝ}
    (hf : Clock f) (hd : interval D) : interval (f '' D) := by
  obtain ⟨l, r, lr, rfl⟩ := hd
  rcases hf.mono with increasing | decreasing
  · exact ⟨f l, f r, increasing.monotone lr,
      hf.cont.continuousOn.image_Icc_of_monotoneOn lr (increasing.monotone.monotoneOn _)⟩
  · exact ⟨f r, f l, decreasing.antitone lr,
      hf.cont.continuousOn.image_Icc_of_antitoneOn lr (decreasing.antitone.antitoneOn _)⟩

/-- The nonempty overlap remains a closed interval when read by the other clock. -/
theorem pull_overlap {f g : ℝ → ℝ} {D I : Set ℝ} (hf : Clock f) (hg : Clock g)
    (hd : interval D) (hi : interval I) (ne : (g '' D ∩ I).Nonempty) :
    interval (f '' {x ∈ D | g x ∈ I}) := by
  have overlap : interval (g '' D ∩ I) := by
    obtain ⟨a, b, _, ab⟩ := pull_clock_image hg hd
    obtain ⟨l, r, _, lr⟩ := hi
    rw [ab, lr, Set.Icc_inter_Icc] at ne ⊢
    exact ⟨_, _, Set.nonempty_Icc.mp ne, rfl⟩
  let read : ℝ → ℝ := fun y => f (Function.invFun g y)
  have clock : Clock read := clock_comp (clock_inv hg) hf
  have readAt (x : ℝ) : read (g x) = f x :=
    congrArg f (Function.leftInverse_invFun hg.bij.1 x)
  have same : f '' {x ∈ D | g x ∈ I} = read '' (g '' D ∩ I) := by
    ext z
    constructor
    · rintro ⟨x, ⟨hx, hgi⟩, rfl⟩
      exact ⟨g x, ⟨Set.mem_image_of_mem _ hx, hgi⟩, readAt x⟩
    · rintro ⟨y, ⟨⟨x, hx, rfl⟩, hgi⟩, rfl⟩
      exact ⟨x, ⟨hx, hgi⟩, (readAt x).symm⟩
  rw [same]
  exact pull_clock_image clock overlap

end Lax610153Proofs
