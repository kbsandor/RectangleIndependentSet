import Lax610153.SweepCharges
import Lax610153Proofs.SlabCosts
import Lax610153Proofs.StripPartition
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Distinct corners in the slab recurrence

Revised TeX lines 975–980 charge the new slabs of one version, one slab
per strip plus one per selected cut. Distinct points are counted once.
-/

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.Regions Lax610153.Groups Lax610153.Predecessor
open Lax610153.StripSchedule Lax610153.WholeStrips Lax610153.SweepCharges
open Lax610153.Versions (Record base)
open scoped Classical

variable {B : Cell} {A : Source B} {m s : ℕ} {r : Record A m s} {X : Sheet m s}

/-- The points of all slab corner incidences in one version. -/
def newCorners (X : Sheet m s) (v : Fin m) (V : Index s → Finset Region) : Set Point :=
  ⋃ i ∈ members X v, ⋃ T ∈ V i, Prod.fst '' corners T

/-- The slab corner points cost at most the per-slab bound times the number
of strips and cuts. The count uses the actual strips in the given version. -/
theorem new_corners_count (hs : 0 < s) (h : presents r X) (v : Fin m)
    (cuts : Index s → Finset ℝ) (V : Index s → Finset Region)
    (leafCount : ∀ i ∈ members X v, (V i).card ≤ (cuts i).card + 1)
    (leafGeometry : ∀ i ∈ members X v, ∀ T ∈ V i,
      IsRegion T ∧ sides T ≤ 128 * ((s + 1) * (base s)^m)^2) :
    (newCorners X v V).Finite ∧
      (newCorners X v V).ncard ≤
        128 * ((s + 1) * (base s)^m)^2 * (Q r X + cutCount (members_finite h v).toFinset cuts) := by
  let W := (members_finite h v).toFinset
  let leaves := W.biUnion V
  let cost := 128 * ((s + 1) * (base s)^m)^2
  have leaf (T : Region) (hT : T ∈ leaves) : IsRegion T ∧ sides T ≤ cost := by
    obtain ⟨i, hi, inV⟩ := Finset.mem_biUnion.mp hT
    exact leafGeometry i ((members_finite h v).mem_toFinset.mp hi) T inV
  have corners_eq : newCorners X v V = ⋃ T ∈ leaves, Prod.fst '' corners T := by
    ext p
    simp only [newCorners, Set.mem_iUnion₂, leaves, Finset.mem_biUnion, W, Set.Finite.mem_toFinset]
    exact ⟨fun ⟨i, hi, T, inV, corner⟩ => ⟨T, ⟨i, hi, inV⟩, corner⟩,
      fun ⟨T, ⟨i, hi, inV⟩, corner⟩ => ⟨i, hi, T, inV, corner⟩⟩
  have leaf_budget : leaves.card ≤ Q r X + cutCount W cuts := by
    have strips : W.card ≤ Q r X := by
      rw [← Set.ncard_eq_toFinset_card (members X v) (members_finite h v)]
      exact strips_le_Q hs h v
    calc
      leaves.card ≤ ∑ i ∈ W, (V i).card := Finset.card_biUnion_le
      _ ≤ ∑ i ∈ W, ((cuts i).card + 1) :=
        Finset.sum_le_sum fun i hi => leafCount i ((members_finite h v).mem_toFinset.mp hi)
      _ = cutCount W cuts + W.card := by rw [Finset.sum_add_distrib]; simp [cutCount]
      _ ≤ _ := by omega
  rw [corners_eq]
  refine ⟨leaves.finite_toSet.biUnion (fun T hT => (corners_finite (leaf T hT).1).image _), ?_⟩
  calc
    _ ≤ ∑ T ∈ leaves, (Prod.fst '' corners T).ncard := leaves.set_ncard_biUnion_le _
    _ ≤ ∑ _T ∈ leaves, cost := Finset.sum_le_sum fun T hT =>
      (Set.ncard_image_le (corners_finite (leaf T hT).1)).trans (leaf T hT).2
    _ = cost * leaves.card := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ leaf_budget

/-- Union the new corners with the earlier ones and optionally take a joint
image. An injective motion preserves the count, and any image satisfies
the same upper bound. Use the identity map when there is no motion. -/
theorem slab_corner_recurrence (hs : 0 < s) (h : presents r X) (v : Fin m)
    (cuts : Index s → Finset ℝ) (V : Index s → Finset Region)
    (leafCount : ∀ i ∈ members X v, (V i).card ≤ (cuts i).card + 1)
    (leafGeometry : ∀ i ∈ members X v, ∀ T ∈ V i,
      IsRegion T ∧ sides T ≤ 128 * ((s + 1) * (base s)^m)^2)
    (earlier : Set Point) (finiteEarlier : earlier.Finite) (move : Point → Point) :
    let next := move '' (earlier ∪ newCorners X v V)
    next.Finite ∧ next.ncard ≤ earlier.ncard +
      128 * ((s + 1) * (base s)^m)^2 * (Q r X + cutCount (members_finite h v).toFinset cuts) := by
  have result := new_corners_count hs h v cuts V leafCount leafGeometry
  have finiteUnion := finiteEarlier.union result.1
  refine ⟨finiteUnion.image _, (Set.ncard_image_le finiteUnion).trans ?_⟩
  exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left result.2 _)

/-- Choose actual slab peelings from the geometric construction and bound
the number of distinct earlier and newly created corner points together. -/
theorem whole_slab_corner_recurrence (hs : 0 < s) (h : presents r X) (v : Fin m)
    (cuts : Index s → Finset ℝ) (earlier : Set Point) (finiteEarlier : earlier.Finite)
    (move : Point → Point) :
    ∃ V : Index s → Finset Region,
      (∀ i ∈ members X v, SlabPeeling ((cuts i).image (portion A i)) (zone A i) (V i) ∧
        (⋃ T ∈ V i, T) = zone A i ∧ ((V i : Set Region).PairwiseDisjoint interior)) ∧
      let next := move '' (earlier ∪ newCorners X v V)
      next.Finite ∧ next.ncard ≤ earlier.ncard +
        128 * ((s + 1) * (base s)^m)^2 * (Q r X + cutCount (members_finite h v).toFinset cuts) := by
  have existsLeaves (i : Index s) : ∃ V : Finset Region, i ∈ members X v →
      SlabPeeling ((cuts i).image (portion A i)) (zone A i) V ∧
      V.card ≤ (cuts i).card + 1 ∧ (⋃ T ∈ V, T) = zone A i ∧
      (V : Set Region).PairwiseDisjoint interior ∧
      (∀ T ∈ V, IsRegion T ∧ sides T ≤ 128 * ((s + 1) * (base s)^m)^2) := by
    by_cases hi : i ∈ members X v
    · obtain ⟨V, peeling, count, cover, disjoint, _, geometry, _⟩ :=
        whole_slab_partition hs h hi (cuts i)
      exact ⟨V, fun _ => ⟨peeling, count, cover, disjoint, geometry⟩⟩
    · exact ⟨∅, fun contra => (hi contra).elim⟩
  choose V data using existsLeaves
  refine ⟨V, fun i hi => ⟨(data i hi).1, (data i hi).2.2.1, (data i hi).2.2.2.1⟩, ?_⟩
  exact slab_corner_recurrence hs h v cuts V
    (fun i hi => (data i hi).2.1) (fun i hi => (data i hi).2.2.2.2) earlier finiteEarlier move

/-- The slab corner and strip mark coefficients both fit the explicit
coefficient used for the three manuscript recurrences. -/
theorem corner_recurrence_coefficients (m s : ℕ) (hm : 4 ≤ m) (hs : 4 ≤ s) :
    let K := (base s)^m
    128 * ((s + 1) * K)^2 ≤ (m * s * K)^32 ∧ 2 * K ≤ (m * s * K)^32 := by
  intro K
  let Z := m * s * K
  have Kpos : 1 ≤ K := by
    exact Nat.succ_le_iff.mpr (pow_pos (Nat.mul_pos (by decide) (pow_pos (by omega : 0 < s) _)) _)
  have large : 16 ≤ Z := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul (Nat.mul_le_mul hm hs) Kpos
  have ms : 4 * s ≤ m * s := Nat.mul_le_mul_right _ hm
  have width : (s + 1) * K ≤ Z := Nat.mul_le_mul_right _ (by omega)
  have marks : 2 * K ≤ Z := Nat.mul_le_mul_right _ (by omega)
  have Zpos : 1 ≤ Z := by omega
  have coefficient : 128 ≤ Z^2 := (by decide : 128 ≤ 16^2).trans (Nat.pow_le_pow_left large 2)
  change 128 * ((s + 1) * K)^2 ≤ Z^32 ∧ 2 * K ≤ Z^32
  constructor
  · calc
      _ ≤ Z^2 * Z^2 := Nat.mul_le_mul coefficient (Nat.pow_le_pow_left width 2)
      _ = Z^4 := (pow_add Z 2 2).symm
      _ ≤ _ := Nat.pow_le_pow_right Zpos (by decide)
  · exact marks.trans (by simpa only [pow_one] using Nat.pow_le_pow_right Zpos (by decide : 1 ≤ 32))

end Lax610153Proofs
