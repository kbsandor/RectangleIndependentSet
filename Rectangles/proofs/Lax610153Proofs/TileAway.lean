import Lax610153Proofs.OmissionBands

namespace Lax610153Proofs

open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation
open Lax610153.Paths Lax610153.Bands Lax610153.BandMaps Lax610153.Predecessor
open Lax610153.Versions (Record)

private theorem union_band_tests {B : Cell} {A : Source B} {m s : ℕ} (r : Record A m s)
    {F : Set (Set Tick)} (finite : F.Finite) (bands : ∀ I ∈ F, Band I ∧ I ⊆ states r) :
    ∃ G, Split (states r) G ∧ G.ncard ≤ 24 * F.ncard + 6 * A.U.ncard ∧
      ∀ I ∈ G, ∀ x ∈ I, ∀ y ∈ I, (x ∈ ⋃₀ F ↔ y ∈ ⋃₀ F) := by
  classical
  choose! origin memOrigin using fun J (hJ : J ∈ F) => (bands J hJ).1.nonempty
  let panel (J : Set Tick) := (origin J).1.1
  let W (J : Set Tick) := time '' J
  have spans (J : Set Tick) (hJ : J ∈ F) : (W J).Nonempty ∧ (W J).OrdConnected ∧
      W J ⊆ Set.Icc (r.R.lo (panel J)) (r.R.hi (panel J)) := by
    obtain ⟨b, inside⟩ := bands J hJ
    refine ⟨b.nonempty.image _, time_band b, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have eq : x.1.1 = panel J := (b.fixed x hx (origin J) (memOrigin J hJ)).1
    exact eq ▸ (inside hx).2
  obtain ⟨G, split, size, stationary⟩ := test_bands r F finite panel W spans
  refine ⟨G, split, size, ?_⟩
  have transfer (I) (hI : I ∈ G) (x) (hx : x ∈ I) (y) (hy : y ∈ I)
      (mem : x ∈ ⋃₀ F) : y ∈ ⋃₀ F := by
    obtain ⟨J, hJ, hxJ⟩ := Set.mem_sUnion.mp mem
    have b := (bands J hJ).1
    have axis : x.1.1 = panel J := (b.fixed x hxJ (origin J) (memOrigin J hJ)).1
    have ty := (stationary I hI x hx y hy J hJ axis).mp (Set.mem_image_of_mem time hxJ)
    have same := (split.band I hI).fixed x hx y hy
    exact Set.mem_sUnion.mpr ⟨J, hJ, from_time b hxJ same ty⟩
  exact fun I hI x hx y hy => ⟨transfer I hI x hx y hy, transfer I hI y hy x hx⟩

/-- Bands invariant under changing copies can be removed from the tiling domain
when every pairing edge stays outside their union. -/
theorem tile_away {B : Cell} {A : Source B} {m s k : ℕ} (r : Record A m s)
    {P : Lax610153.Walks.System} (p : Paired P) (sub : ∀ x y, P x y → r.P x y)
    {z : ℕ} (cost : domainCost P z) {F : Set (Set Tick)} (finite : F.Finite)
    (bands : ∀ I ∈ F, Band I ∧ I ⊆ states r)
    (flip : ∀ x, x ∈ ⋃₀ F ↔ other x ∈ ⋃₀ F) (avoid : ∀ x y, P x y → x ∉ ⋃₀ F)
    (few : short P k) :
    ∃ U, Lax610153.Strips.Tiling (states r \ ⋃₀ F) P U ∧ (∀ u ∈ U, u.len ≤ k) ∧
      (Lax610153.Strips.locations U).ncard ≤
        (k+1)^2 * (24 * (z + F.ncard + 2 * r.D.ncard) + 12 * A.U.ncard) := by
  obtain ⟨G, charts, countG⟩ := chart_by_cost r sub cost
  obtain ⟨H, tests, countH, constant⟩ := union_band_tests r finite bands
  obtain ⟨refined, countRefined, refineTo⟩ := chart_join charts tests
  let K := {I ∈ overlap G H | ∀ x ∈ I, x ∉ ⋃₀ F}
  have inclusion : K ⊆ overlap G H := fun _ hI => hI.1
  have cover : ⋃₀ K = states r \ ⋃₀ F := by
    ext x
    constructor
    · rintro ⟨I, hI, hx⟩
      exact ⟨refined.union ▸ Set.mem_sUnion_of_mem hx hI.1, hI.2 x hx⟩
    · rintro ⟨inside, outside⟩
      obtain ⟨I, hI, hx⟩ := Set.mem_sUnion.mp (refined.union.symm ▸ inside)
      obtain ⟨J, hJ, includes⟩ := refineTo I hI
      have away : ∀ y ∈ I, y ∉ ⋃₀ F := fun y hy =>
        fun hyF => outside ((constant J hJ x (includes hx) y (includes hy)).mpr hyF)
      exact Set.mem_sUnion.mpr ⟨I, ⟨hI, away⟩, hx⟩
  have restricted : Charts (states r \ ⋃₀ F) P K := by
    refine ⟨⟨⟨refined.finite.subset inclusion, fun I hI => refined.band I hI.1,
      fun I hI J hJ ne => refined.apart hI.1 hJ.1 ne⟩, cover⟩,
      fun I hI => refined.start I hI.1, fun I hI => refined.status I hI.1,
      fun I hI => refined.arrive I hI.1, ?_, ?_⟩
    · exact fun x y h => ⟨refined.stays x y h, avoid x y h⟩
    · exact fun x h => ⟨refined.flip x h.1, fun hm => h.2 ((flip x).mpr hm)⟩
  obtain ⟨Q, q, countQ, windows⟩ := forward_windows r p sub restricted k
  obtain ⟨U, til, _, lens, num⟩ :=
    strips_from_windows p restricted (fun x y xy => arc_separate r x y (sub x y xy)) few q windows
  have countK := Set.ncard_le_ncard inclusion refined.finite
  have boundK : K.ncard ≤ 24 * (z + F.ncard + 2 * r.D.ncard) + 12 * A.U.ncard := by omega
  refine ⟨U, til, lens, num.trans ?_⟩
  rw [pow_two, mul_assoc]
  exact Nat.mul_le_mul_left _ (countQ.trans (Nat.mul_le_mul_left _ boundK))

end Lax610153Proofs
