import Lax610153.PositionTests
import Lax610153Proofs.BandOverlay
import Lax610153Proofs.ClockBand
import Lax610153Proofs.ClockLaws

namespace Lax610153Proofs
open Lax610153.Groups Lax610153.Bands Lax610153.TimeRanges Lax610153.Orientation
open Lax610153.Predecessor Lax610153.Subdivision Lax610153.Refinement Lax610153.PositionTests

private def forgetCopy (x : Tick) : Tick := (x.1, false)

private def testBand (p : Set Cell × Set ℝ) : Set Tick :=
  {x | x.1.1 = p.1 ∧ x.2 = false ∧ time x ∈ p.2}

private theorem test_is_band {p : Set Cell × Set ℝ}
    (nonempty : p.2.Nonempty) (connected : p.2.OrdConnected) : Band (testBand p) := by
  obtain ⟨s, hs⟩ := nonempty
  refine ⟨⟨((p.1, s), false), rfl, rfl, hs⟩, ?_, ?_⟩
  · intro x hx y hy
    exact ⟨hx.1.trans hy.1.symm, hx.2.1.trans hy.2.1.symm⟩
  · intro x hx y hy z xz lower upper
    exact ⟨xz.1.symm.trans hx.1, xz.2.symm.trans hx.2.1,
      connected.out hx.2.2 hy.2.2 ⟨lower, upper⟩⟩

theorem active_hits {ι : Type} {B : Cell} {A : Source B} {N : Layout B}
    {G : Lax610153.Children.Family A N} {J : Link → Set ℝ} {R V : Ranges}
    {partition : Set Cell → Set (Set ℝ)} (t : TestPartition G J R V partition)
    (S : Set ι) (finite : S.Finite) (f : ι → Set Tick) (bands : ∀ i ∈ S, Band (f i))
    (apart : ∀ i ∈ S, ∀ j ∈ S, ∀ x ∈ f i, ∀ y ∈ f j, x.1 = y.1 → i = j) :
    let hits := {p : ι × Set Cell × Set ℝ | p.1 ∈ S ∧ p.2.1 ∈ A.U ∧
      p.2.2 ∈ partition p.2.1 ∧ ∃ x ∈ f p.1, x.1.1 = p.2.1 ∧ time x ∈ p.2.2}
    hits.Finite ∧ hits.ncard ≤ S.ncard + (12 * (links G).ncard + 3 * A.U.ncard) := by
  intro hits
  let keys := {p : Set Cell × Set ℝ | p.1 ∈ A.U ∧ p.2 ∈ partition p.1}
  let row (i : ι) := forgetCopy '' f i
  have commonRow {i j : ι} (hi : i ∈ S) (hj : j ∈ S) {x : Tick}
      (xi : x ∈ row i) (xj : x ∈ row j) : i = j := by
    obtain ⟨y, hy, eqy⟩ := xi
    obtain ⟨z, hz, eqz⟩ := xj
    have position : (forgetCopy y).1 = (forgetCopy z).1 := congrArg Prod.fst (eqy.trans eqz.symm)
    exact apart i hi j hj y hy z hz position
  have commonTest {k l : Set Cell × Set ℝ} (hk : k ∈ keys) (hl : l ∈ keys) {x : Tick}
      (xk : x ∈ testBand k) (xl : x ∈ testBand l) : k = l := by
    rcases k with ⟨C, K⟩
    rcases l with ⟨D, L⟩
    have same : C = D := xk.1.symm.trans xl.1
    subst D
    by_contra ne
    have intervalNe : K ≠ L := fun eq => ne (Prod.ext rfl eq)
    exact Set.disjoint_left.mp (t.apart C hk.1 hk.2 hl.2 intervalNe) xk.2.2 xl.2.2
  have rows : Pieces (row '' S) := by
    refine ⟨finite.image _, ?_, ?_⟩
    · rintro _ ⟨i, hi, rfl⟩
      exact band_image (bands i hi) (fun x hx y hy => ⟨((bands i hi).fixed x hx y hy).1, rfl⟩)
        id_clock (fun _ _ => rfl)
    · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ ne
      exact Set.disjoint_left.mpr fun _ hx hy => ne (congrArg row (commonRow hi hj hx hy))
  have tests : Pieces (testBand '' keys) := by
    refine ⟨t.finite.image _, ?_, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact test_is_band (t.each _ hp.1 _ hp.2).1 (t.each _ hp.1 _ hp.2).2
    · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ ne
      exact Set.disjoint_left.mpr fun _ hx hy => ne (congrArg testBand (commonTest hp hq hx hy))
  let intersect (p : ι × Set Cell × Set ℝ) := row p.1 ∩ testBand p.2
  have meets {p : ι × Set Cell × Set ℝ} (hp : p ∈ hits) : (intersect p).Nonempty := by
    obtain ⟨x, hx, eq, ht⟩ := hp.2.2.2
    exact ⟨forgetCopy x, ⟨x, hx, rfl⟩, eq, rfl, ht⟩
  have lands : Set.MapsTo intersect hits (overlap (row '' S) (testBand '' keys)) :=
    fun p hp => ⟨meets hp, row p.1, ⟨p.1, hp.1, rfl⟩, testBand p.2,
      ⟨p.2, ⟨hp.2.1, hp.2.2.1⟩, rfl⟩, rfl⟩
  have injective : Set.InjOn intersect hits := by
    intro p hp q hq eq
    obtain ⟨x, hx⟩ := meets hp
    have hy : x ∈ intersect q := eq ▸ hx
    exact Prod.ext (commonRow hp.1 hq.1 hx.1 hy.1)
      (commonTest ⟨hp.2.1, hp.2.2.1⟩ ⟨hq.2.1, hq.2.2.1⟩ hx.2 hy.2)
  obtain ⟨pieces, count⟩ := band_overlay rows tests
  refine ⟨(finite.prod t.finite).subset (fun p hp => ⟨hp.1, hp.2.1, hp.2.2.1⟩), ?_⟩
  calc
    hits.ncard ≤ (overlap (row '' S) (testBand '' keys)).ncard :=
      Set.ncard_le_ncard_of_injOn intersect lands injective pieces.finite
    _ ≤ (row '' S).ncard + (testBand '' keys).ncard := count
    _ ≤ S.ncard + (12 * (links G).ncard + 3 * A.U.ncard) :=
      Nat.add_le_add (Set.ncard_image_le finite) ((Set.ncard_image_le t.finite).trans t.count)

end Lax610153Proofs
