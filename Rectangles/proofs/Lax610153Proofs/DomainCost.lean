import Lax610153.BandMaps
import Lax610153Proofs.DomainCharts
import Lax610153Proofs.ReflectStop

namespace Lax610153Proofs
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Copies
open Lax610153.Bands Lax610153.Orientation Lax610153.Paths Lax610153.ItineraryWindows
open Lax610153.BandMaps Lax610153.Versions Lax610153.Predecessor

/-- Domain bands can be refined into charts on which every active pairing
has a fixed arrival copy and a clock. -/
theorem cost_from_domain {B : Cell} {A : Source B} {m s z : ℕ} (r : Record A m s)
    {P : Lax610153.Walks.System} (p : Paired P) (sub : ∀ x y, P x y → r.P x y)
    (d : domainCost P z) : Cost P (24 * (z + 2 * r.D.ncard) + 6 * A.U.ncard) := by
  obtain ⟨F, finite, size, band, cover⟩ := d
  have source (I : Set Tick) (hI : I ∈ F) : I ⊆ states r := by
    intro x hx
    have member : x ∈ dom P := cover ▸ Set.mem_sUnion_of_mem hx hI
    obtain ⟨y, xy⟩ := member
    exact pair_inside r x y (sub x y xy)
  have domain (x : Tick) : x ∈ ⋃₀ F ↔ ∃ y, P x y := by
    rw [cover]
    rfl
  obtain ⟨G, charts, count⟩ := domain_charts r sub F finite
    (fun I hI => ⟨band I hI, source I hI⟩) domain
  let active : Set (Set Tick) := {I ∈ G | I ⊆ dom P}
  have included : active ⊆ G := fun _ hI => hI.1
  have activeCover : ⋃₀ active = dom P := by
    ext x
    constructor
    · rintro ⟨I, hI, hx⟩
      exact hI.2 hx
    · rintro ⟨y, xy⟩
      have xIn : x ∈ ⋃₀ G := charts.union.symm ▸ charts.stays x y xy
      obtain ⟨I, hI, hx⟩ := Set.mem_sUnion.mp xIn
      have allActive : I ⊆ dom P := by
        intro u hu
        by_contra inactive
        have stopU : stop P u := fun v uv => inactive ⟨v, uv⟩
        exact (charts.status I hI x hx u hu).mpr stopU y xy
      exact Set.mem_sUnion_of_mem hx ⟨hI, allActive⟩
  refine ⟨p.matching, active,
    ⟨⟨charts.finite.subset included, fun I hI => charts.band I (included hI),
      charts.apart.subset included⟩, activeCover⟩, ?_, ?_⟩
  · have card := Set.ncard_le_ncard included charts.finite
    omega
  · intro I hI
    have map := turn_clock r sub charts (included hI)
    refine ⟨⟨?_, ?_⟩, hI.2⟩
    · intro x hx y hy
      have same := map.fixed x hx y hy
      exact ⟨same.1, by simpa only [turn, other, Bool.not_not] using congrArg Bool.not same.2⟩
    · obtain ⟨c, clock, reads⟩ := map.read
      exact ⟨c, clock, fun x hx => reads x hx⟩

theorem domain_from_cost {P : Lax610153.Walks.System} {a : ℕ} (p : Cost P a) :
    domainCost P a := by
  obtain ⟨_, F, split, count, _⟩ := p
  exact ⟨F, split.finite, count, split.band, split.union⟩

end Lax610153Proofs
