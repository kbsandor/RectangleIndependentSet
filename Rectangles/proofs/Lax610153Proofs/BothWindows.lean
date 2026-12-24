import Lax610153.Readings
import Lax610153Proofs.ForwardWindows
import Lax610153Proofs.BandOverlay

namespace Lax610153Proofs
open Lax610153.Groups Lax610153.Bands Lax610153.TimeRanges Lax610153.Walks
open Lax610153.Orientation Lax610153.ItineraryWindows
open Lax610153.Predecessor Lax610153.Versions

theorem flip_band {I : Set Tick} (b : Band I) : Band (other '' I) := by
  refine band_image b ?_ id_clock (fun _ _ => rfl)
  intro x hx y hy
  have same := b.fixed x hx y hy
  exact ⟨same.1, congrArg Bool.not same.2⟩

private theorem mem_flip_band {I : Set Tick} {x : Tick} : x ∈ other '' I ↔ other x ∈ I := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa only [other_other] using hy
  · exact fun hx => ⟨other x, hx, other_other x⟩

private theorem flip_pieces {G : Set (Set Tick)} (g : Pieces G) :
    Pieces ((fun I : Set Tick => other '' I) '' G) := by
  refine ⟨g.finite.image _, ?_, ?_⟩
  · rintro _ ⟨I, hi, rfl⟩
    exact flip_band (g.band I hi)
  · rintro _ ⟨I, hi, rfl⟩ _ ⟨J, hj, rfl⟩ diff
    have ne : I ≠ J := fun eq => diff (congrArg (fun K : Set Tick => other '' K) eq)
    exact Set.disjoint_left.mpr fun _ hx hy =>
      Set.disjoint_left.mp (g.apart hi hj ne) (mem_flip_band.mp hx) (mem_flip_band.mp hy)

/-- One time-band partition controls the forward route from either copy. -/
theorem both_windows {B : Cell} {A : Source B} {m s : ℕ} (r : Record A m s)
    {P : Lax610153.Walks.System} (p : Paired P) (sub : ∀ x y, P x y → r.P x y)
    {F : Set (Set Tick)} (h : Charts (states r) P F) (k : ℕ) :
    ∃ G, Split (states r) G ∧ G.ncard ≤ 2 * (k + 1) * F.ncard ∧
      ∀ I ∈ G, ∀ x ∈ I, ∀ y ∈ I, ∀ i ≤ k,
        constantOn F (route P x i) (route P y i) ∧
        constantOn F (route P (other x) i) (route P (other y) i) := by
  obtain ⟨G, g, size, windows⟩ := forward_windows r p sub h k
  let H := (fun I : Set Tick => other '' I) '' G
  obtain ⟨pieces, count⟩ := band_overlay g.toPieces (flip_pieces g.toPieces)
  refine ⟨overlap G H, ⟨pieces, ?_⟩, ?_, ?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨K, hK, hxK⟩ := Set.mem_sUnion.mp hx
      obtain ⟨_, I, hI, J, _, rfl⟩ := hK
      rw [← g.union]
      exact Set.mem_sUnion.mpr ⟨I, hI, hxK.1⟩
    · intro hx
      have inG : x ∈ ⋃₀ G := by rwa [g.union]
      have otherInG : other x ∈ ⋃₀ G := by rw [g.union]; exact h.flip x hx
      obtain ⟨I, hI, hxI⟩ := Set.mem_sUnion.mp inG
      obtain ⟨J, hJ, hxJ⟩ := Set.mem_sUnion.mp otherInG
      have member : x ∈ I ∩ other '' J := ⟨hxI, mem_flip_band.mpr hxJ⟩
      exact Set.mem_sUnion.mpr ⟨I ∩ other '' J, ⟨⟨x, member⟩, I, hI, other '' J,
        ⟨J, hJ, rfl⟩, rfl⟩, member⟩
  · have hsize : H.ncard ≤ G.ncard := Set.ncard_image_le g.finite
    calc
      (overlap G H).ncard ≤ G.ncard + H.ncard := count
      _ ≤ (k + 1) * F.ncard + (k + 1) * F.ncard :=
        Nat.add_le_add size (hsize.trans size)
      _ = 2 * (k + 1) * F.ncard := by rw [Nat.mul_assoc, two_mul]
  · rintro _ ⟨_, I, hI, _, ⟨J, hJ, rfl⟩, rfl⟩ x hx y hy i le
    obtain ⟨K, hK, first⟩ := windows.tests I hI i le
    obtain ⟨L, hL, second⟩ := windows.tests J hJ i le
    exact ⟨⟨K, hK, first x hx.1, first y hy.1⟩,
      ⟨L, hL, second _ (mem_flip_band.mp hx.2), second _ (mem_flip_band.mp hy.2)⟩⟩

end Lax610153Proofs
