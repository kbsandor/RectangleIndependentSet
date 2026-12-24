import Lax610153.ItineraryWindows
import Lax610153Proofs.BandBounds

namespace Lax610153Proofs

open Lax610153.Groups Lax610153.Predecessor Lax610153.Versions
open Lax610153.TimeRanges Lax610153.Bands Lax610153.BandRegions
open Lax610153.ItineraryWindows Lax610153.Orientation

/-- Near an interior time in a row image, each time has a lift in the
specified open interval of source parameters. The clock determines one
orientation for the whole row. The proof allows arbitrary choices of
open or closed endpoints for the source band. -/
theorem row_neighborhood {B : Cell} {A : Source B} {m s : ℕ} (r : Record A m s)
    {I : Set Tick} {f : Tick → Tick} {t : Tick} {l u : ℝ}
    (band : Band I) (localMap : LocalMap I f) (sub : f '' I ⊆ states r)
    (ht : t ∈ I) (target : time (f t) ∈ Set.Ioo (lower (f '' I)) (upper (f '' I)))
    (source : time t ∈ Set.Ioo l u) :
    ∃ (increasing : Bool) (a b : ℝ), time (f t) ∈ Set.Ioo a b ∧
      ∀ y ∈ Set.Ioo a b, ∃ t' ∈ I, time t' ∈ Set.Ioo l u ∧ time (f t') = y ∧
        sameCopy (f t') (f t) ∧
        (time t' ≤ time t ↔ if increasing then y ≤ time (f t) else time (f t) ≤ y) := by
  obtain ⟨c, clock, read⟩ := localMap.read
  have imageBand := band_image band localMap.fixed clock read
  have cover := (band_bounds r imageBand sub).2.2.2
  let a := max (lower (f '' I)) (min (c l) (c u))
  let b := min (upper (f '' I)) (max (c l) (c u))
  have near : time (f t) ∈ Set.Ioo a b := by
    have bounds : min (c l) (c u) < time (f t) ∧ time (f t) < max (c l) (c u) := by
      rw [read t ht]
      rcases clock.mono with inc | dec
      · exact ⟨(min_le_left _ _).trans_lt (inc source.1),
          (inc source.2).trans_le (le_max_right _ _)⟩
      · exact ⟨(min_le_right _ _).trans_lt (dec source.2),
          (dec source.1).trans_le (le_max_left _ _)⟩
    exact ⟨max_lt_iff.mpr ⟨target.1, bounds.1⟩, lt_min_iff.mpr ⟨target.2, bounds.2⟩⟩
  have lift (y : ℝ) (hy : y ∈ Set.Ioo a b) :
      ∃ t' ∈ I, time (f t') = y ∧ sameCopy (f t') (f t) ∧
        min (c l) (c u) < c (time t') ∧ c (time t') < max (c l) (c u) := by
    have low := max_lt_iff.mp hy.1
    have high := lt_min_iff.mp hy.2
    obtain ⟨_, ⟨t', ht', rfl⟩, eq⟩ := cover (show y ∈ Set.Ioo _ _ from ⟨low.1, high.1⟩)
    refine ⟨t', ht', eq, localMap.fixed t' ht' t ht, ?_, ?_⟩
    · rw [← read t' ht', eq]
      exact low.2
    · rw [← read t' ht', eq]
      exact high.2
  have lu := source.1.trans source.2
  rcases clock.mono with inc | dec
  · refine ⟨true, a, b, near, ?_⟩
    intro y hy
    obtain ⟨t', ht', eq, same, low, high⟩ := lift y hy
    rw [min_eq_left (inc lu).le] at low
    rw [max_eq_right (inc lu).le] at high
    refine ⟨t', ht', ⟨inc.lt_iff_lt.mp low, inc.lt_iff_lt.mp high⟩, eq, same, ?_⟩
    change time t' ≤ time t ↔ y ≤ time (f t)
    rw [← eq, read t' ht', read t ht]
    exact inc.le_iff_le.symm
  · refine ⟨false, a, b, near, ?_⟩
    intro y hy
    obtain ⟨t', ht', eq, same, low, high⟩ := lift y hy
    rw [min_eq_right (dec lu).le] at low
    rw [max_eq_left (dec lu).le] at high
    refine ⟨t', ht', ⟨dec.lt_iff_gt.mp high, dec.lt_iff_gt.mp low⟩, eq, same, ?_⟩
    change time t' ≤ time t ↔ time (f t) ≤ y
    rw [← eq, read t' ht', read t ht]
    exact dec.le_iff_ge.symm

end Lax610153Proofs
