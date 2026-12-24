import Lax610153.BandRegions
import Lax610153Proofs.ClockBand

namespace Lax610153Proofs
open Lax610153.Groups Lax610153.Predecessor Lax610153.Versions
open Lax610153.TimeRanges Lax610153.Bands Lax610153.BandRegions

/-- A band in a record lies on one panel, and its time image contains the
entire open interval between its infimum and supremum. -/
theorem band_bounds {B : Cell} {A : Source B} {m s : ℕ} (r : Record A m s)
    {I : Set Tick} (b : Band I) (sub : I ⊆ states r) :
    panel I ∈ A.U ∧ lower I ≤ upper I ∧
    (∀ x ∈ I, x.1.1 = panel I ∧ time x ∈ Set.Icc (lower I) (upper I)) ∧
    Set.Ioo (lower I) (upper I) ⊆ time '' I := by
  have chosen := b.nonempty.choose_spec
  have chosenPanel : panel I = b.nonempty.choose.1.1 := by
    rw [panel, dif_pos b.nonempty]
  have samePanel (x : Tick) (hx : x ∈ I) : x.1.1 = panel I :=
    (b.fixed x hx _ chosen).1.trans chosenPanel.symm
  have nonempty : (time '' I).Nonempty := b.nonempty.image time
  have lo : BddBelow (time '' I) := by
    refine ⟨r.R.lo (panel I), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [← samePanel x hx]
    exact (sub hx).2.1
  have hi : BddAbove (time '' I) := by
    refine ⟨r.R.hi (panel I), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [← samePanel x hx]
    exact (sub hx).2.2
  refine ⟨chosenPanel.symm ▸ (sub chosen).1, csInf_le_csSup nonempty lo hi, ?_, ?_⟩
  · intro x hx
    have tx := Set.mem_image_of_mem time hx
    exact ⟨samePanel x hx, csInf_le lo tx, le_csSup hi tx⟩
  · intro t ht
    obtain ⟨x, hx, xt⟩ := exists_lt_of_csInf_lt nonempty ht.1
    obtain ⟨y, hy, ty⟩ := exists_lt_of_lt_csSup nonempty ht.2
    exact (time_band b).out hx hy ⟨xt.le, ty.le⟩

end Lax610153Proofs
