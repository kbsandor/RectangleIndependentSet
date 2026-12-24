import Lax610153.ItineraryWindows
import Lax610153Proofs.BandOverlay
import Lax610153Proofs.ClockBand

/-!
# Refine a band split by its next itinerary symbol
-/

namespace Lax610153Proofs
open Lax610153.Bands Lax610153.ItineraryWindows Lax610153.TimeRanges

theorem window_split {D : Set Tick} {F G : Set (Set Tick)} {f : Tick → Tick}
    (a : Split D F) (b : Split D G) (bij : Function.Bijective f) (onto : f '' D = D)
    (step : ∀ I ∈ F, LocalMap I f) :
    ∃ H : Set (Set Tick), Split D H ∧ H.ncard ≤ F.ncard + G.ncard ∧
      ∀ I ∈ H, ∃ J ∈ F, ∃ K ∈ G, I ⊆ J ∧ Set.MapsTo f I K := by
  let images := (fun I => f '' I) '' F
  have imagePieces : Pieces images := by
    refine ⟨a.finite.image _, ?_, ?_⟩
    · rintro _ ⟨I, hi, rfl⟩
      obtain ⟨c, clock, read⟩ := (step I hi).read
      exact band_image (a.band I hi) (step I hi).fixed clock read
    · rintro _ ⟨I, hi, rfl⟩ _ ⟨J, hj, rfl⟩ ne
      have different : I ≠ J := fun eq => ne (congrArg (fun K => f '' K) eq)
      apply Set.disjoint_left.mpr
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, common⟩
      exact Set.disjoint_left.mp (a.apart hi hj different) hx (bij.1 common ▸ hy)
  let O := overlap images G
  obtain ⟨pieces, count⟩ := band_overlay imagePieces b.toPieces
  let H := pull f O
  have pull_shape {K : Set Tick} (hK : K ∈ O) :
      ∃ I ∈ F, ∃ J ∈ G, f ⁻¹' K = I ∩ f ⁻¹' J := by
    obtain ⟨_, _, ⟨I, hi, rfl⟩, J, hj, rfl⟩ := hK
    refine ⟨I, hi, J, hj, ?_⟩
    ext x
    constructor
    · rintro ⟨⟨y, hy, eq⟩, hit⟩
      exact ⟨bij.1 eq ▸ hy, hit⟩
    · rintro ⟨hx, hit⟩
      exact ⟨⟨x, hx, rfl⟩, hit⟩
  have pullBand {K : Set Tick} (hK : K ∈ O) : Band (f ⁻¹' K) := by
    obtain ⟨I, hi, J, hj, eq⟩ := pull_shape hK
    obtain ⟨c, clock, read⟩ := (step I hi).read
    rw [eq]
    apply band_preimage (a.band I hi) (b.band J hj) (step I hi).fixed clock read
    rw [← eq]
    obtain ⟨y, hy⟩ := (pieces.band K hK).nonempty
    obtain ⟨x, rfl⟩ := bij.2 y
    exact ⟨x, hy⟩
  have countH : H.ncard ≤ F.ncard + G.ncard :=
    (Set.ncard_image_le pieces.finite).trans
      (count.trans (Nat.add_le_add_right (Set.ncard_image_le a.finite) _))
  refine ⟨H, ⟨⟨pieces.finite.image _, ?_, ?_⟩, ?_⟩, countH, ?_⟩
  · rintro _ ⟨K, hK, rfl⟩
    exact pullBand hK
  · rintro _ ⟨K, hK, rfl⟩ _ ⟨J, hJ, rfl⟩ ne
    have neq : K ≠ J := fun eq => ne (congrArg (fun W => f ⁻¹' W) eq)
    exact Set.disjoint_left.mpr fun _ hx hy => Set.disjoint_left.mp (pieces.apart hK hJ neq) hx hy
  · ext x
    constructor
    · rintro ⟨_, ⟨K, hK, rfl⟩, hx⟩
      obtain ⟨I, hi, J, hj, eq⟩ := pull_shape hK
      change x ∈ f ⁻¹' K at hx
      rw [eq] at hx
      rw [← a.union]
      exact ⟨I, hi, hx.1⟩
    · intro hx
      have fx : f x ∈ D := onto ▸ Set.mem_image_of_mem f hx
      rw [← a.union] at hx
      rw [← b.union] at fx
      obtain ⟨I, hi, xi⟩ := hx
      obtain ⟨J, hj, xj⟩ := fx
      let K := (f '' I) ∩ J
      have inK : f x ∈ K := ⟨Set.mem_image_of_mem f xi, xj⟩
      have hK : K ∈ O := ⟨⟨f x, inK⟩, f '' I, Set.mem_image_of_mem _ hi, J, hj, rfl⟩
      exact ⟨f ⁻¹' K, Set.mem_image_of_mem _ hK, inK⟩
  · rintro _ ⟨K, hK, rfl⟩
    obtain ⟨I, hi, J, hj, eq⟩ := pull_shape hK
    change ∃ I' ∈ F, ∃ J' ∈ G, f ⁻¹' K ⊆ I' ∧ Set.MapsTo f (f ⁻¹' K) J'
    rw [eq]
    exact ⟨I, hi, J, hj, Set.inter_subset_left, fun _ hx => hx.2⟩

end Lax610153Proofs
