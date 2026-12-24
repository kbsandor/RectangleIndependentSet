import Lax610153.ItineraryWindows
import Lax610153Proofs.ClockBand

namespace Lax610153Proofs
open Lax610153.Bands Lax610153.TimeRanges Lax610153.ItineraryWindows

theorem trim_band {I : Set Tick} (b : Band I) (J : Set ℝ) (c : J.OrdConnected)
    (sub : J ⊆ time '' I) (ne : J.Nonempty) :
    Band (I ∩ time ⁻¹' J) ∧ time '' (I ∩ time ⁻¹' J) = J := by
  have lift {t : ℝ} (ht : t ∈ J) : t ∈ time '' (I ∩ time ⁻¹' J) := by
    obtain ⟨x, hx, eq⟩ := sub ht
    exact ⟨x, ⟨hx, show time x ∈ J from eq.symm ▸ ht⟩, eq⟩
  have nonempty : (I ∩ time ⁻¹' J).Nonempty := by
    obtain ⟨t, ht⟩ := ne
    obtain ⟨x, hx, _⟩ := lift ht
    exact ⟨x, hx⟩
  refine ⟨⟨nonempty, fun x hx y hy => b.fixed x hx.1 y hy.1, ?_⟩, Set.Subset.antisymm ?_ (fun _ ht => lift ht)⟩
  · intro x hx y hy z same lower upper
    have inBand := b.between x hx.1 y hy.1 z same lower upper
    have inTime : time z ∈ J := c.out hx.2 hy.2 ⟨lower, upper⟩
    exact ⟨inBand, inTime⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hx.2

theorem trimmed_row {I : Set Tick} (b : Band I) (J : Set ℝ) (c : J.OrdConnected)
    (sub : J ⊆ time '' I) (ne : J.Nonempty) {f : Tick → Tick} (m : LocalMap I f) :
    Band (f '' (I ∩ time ⁻¹' J)) := by
  obtain ⟨clock, clockLaw, read⟩ := m.read
  exact band_image (trim_band b J c sub ne).1
    (fun x hx y hy => m.fixed x hx.1 y hy.1) clockLaw (fun x hx => read x hx.1)

end Lax610153Proofs
