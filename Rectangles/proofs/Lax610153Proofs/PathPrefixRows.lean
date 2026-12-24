import Lax610153.StripPrefixes
import Lax610153Proofs.TrimBand

namespace Lax610153Proofs
open Lax610153.Bands Lax610153.TimeRanges Lax610153.ItineraryWindows Lax610153.Strips
open Lax610153.StripPrefixes

/-- A time prefix of the starting interval has a band image in each
row of the path strip, whenever the prefix is nonempty. -/
theorem path_prefix_rows {P : Lax610153.Walks.System} {u : Strip} (path : Path P u) (z : ℝ) :
    intervals (pathReading u z) (u.len + 1) := by
  have rowZero : row u 0 = u.start := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change u.route y 0 ∈ u.start
      rwa [path.beginAt y hy]
    · intro hx
      exact ⟨x, hx, path.beginAt x hx⟩
  have startBand : Band u.start := rowZero ▸ path.interval 0 (Nat.zero_le _)
  let J := (time '' u.start) ∩ Set.Iic z
  have JOrder : J.OrdConnected :=
    (time_band startBand).inter (inferInstance : (Set.Iic z).OrdConnected)
  let keys : Set (Fin (u.len + 1)) := {_i | J.Nonempty}
  let slice (i : Fin (u.len + 1)) := (fun x => u.route x i) '' (u.start ∩ time ⁻¹' J)
  have finite : keys.Finite := Set.toFinite _
  refine ⟨slice '' keys, finite.image _, ?_, ?_, ?_⟩
  · calc
      (slice '' keys).ncard ≤ keys.ncard := Set.ncard_image_le finite
      _ ≤ (Set.univ : Set (Fin (u.len + 1))).ncard :=
        Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
      _ = _ := by rw [Set.ncard_univ, Nat.card_fin]
  · rintro _ ⟨i, hi, rfl⟩
    have le := Nat.le_of_lt_succ i.isLt
    have map : LocalMap u.start (fun x => u.route x i) := by
      refine ⟨?_, path.transport i le⟩
      intro x hx y hy
      exact (path.interval i le).fixed _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact trimmed_row startBand J JOrder Set.inter_subset_left hi map
  · intro a
    constructor
    · rintro ⟨x, hx, xz, i, hi, same⟩
      let key : Fin (u.len + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
      have atJ : time x ∈ J := ⟨Set.mem_image_of_mem time hx, xz⟩
      have hit : key ∈ keys := ⟨time x, atJ⟩
      exact ⟨slice key, Set.mem_image_of_mem slice hit, u.route x i, ⟨x, ⟨hx, atJ⟩, rfl⟩, same⟩
    · rintro ⟨_, ⟨i, _, rfl⟩, _, ⟨x, hx, rfl⟩, same⟩
      exact ⟨x, hx.1, hx.2.2, i, Nat.le_of_lt_succ i.isLt, same⟩

end Lax610153Proofs
