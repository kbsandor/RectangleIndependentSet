import Lax610153.CycleDivision
import Lax610153Proofs.ActualTrace
import Lax610153Proofs.BrokenStrip
import Lax610153Proofs.MovingStrip
import Lax610153Proofs.NoReverseSymbol
import Lax610153Proofs.PartsTest
import Lax610153Proofs.TransportClock

namespace Lax610153Proofs
open Lax610153.Groups Lax610153.Bands Lax610153.TimeRanges Lax610153.Transfer
open Lax610153.Subdivision Lax610153.Predecessor Lax610153.Refinement Lax610153.Walks
open Lax610153.Returns Lax610153.PositionTests Lax610153.CyclicStrip
open Lax610153.CycleDivision Lax610153.StripFamily Lax610153.Paths
open scoped BigOperators

variable {B : Cell} {A : Source B} {N : Layout B}
variable {G : Lax610153.Children.Family A N} {H : Entry → Set ℝ}
variable {J L : Entry × Entry → Set ℝ} {V : Ranges} {partition : Set Cell → Set (Set ℝ)}
variable {m s : ℕ}

/-- Keep intact slices with their transported clocks. Open the other slices
into a relation whose walk lengths are bounded by one moving block. -/
theorem division_exists (r : Lax610153.Versions.Record A m s) (R : Set (Cycle s))
    (rings : Rings r R) (tr : Transfers G H J) (bnd : Bounded G H J L r.R V)
    (proj : Projects (change G J r.R V)) (t : TestPartition G J r.R V partition) :
    ∃ D, Division R (change G J r.R V) D ∧
      D.ncard ≤ 6 * (∑ C ∈ rings.finite.toFinset, (strip_hits C A.U partition).ncard) + R.ncard := by
  classical
  choose Parts finite count apart cover classify using fun C : R =>
    parts_test (rings.regular C C.property) t (fun x hx i hi => rings.inside C C.property i hi x hx)
  let slices (C : Cycle s) : Finset (Slice s) :=
    if hC : C ∈ R then (finite ⟨C, hC⟩).toFinset.image (Prod.mk C) else ∅
  let allSlices := rings.finite.toFinset.biUnion slices
  let D : Set (Slice s) := allSlices
  have mem_slices (C : Cycle s) (hC : C ∈ R) (p : Slice s) :
      p ∈ slices C ↔ ∃ W ∈ Parts ⟨C, hC⟩, (C, W) = p := by
    simp only [slices, dif_pos hC, Finset.mem_image, Set.Finite.mem_toFinset]
  have mem_D (p : Slice s) : p ∈ D ↔ ∃ hC : p.1 ∈ R, p.2 ∈ Parts ⟨p.1, hC⟩ := by
    change p ∈ allSlices ↔ _
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨C, hC, hp⟩
      have member := rings.finite.mem_toFinset.mp hC
      obtain ⟨W, hW, rfl⟩ := (mem_slices C member p).mp hp
      exact ⟨member, hW⟩
    · rintro ⟨hC, hp⟩
      exact ⟨p.1, rings.finite.mem_toFinset.mpr hC, (mem_slices p.1 hC p).mpr ⟨p.2, hp, rfl⟩⟩
  refine ⟨D, ⟨allSlices.finite_toSet, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro p hp
    exact ((mem_D p).mp hp).choose
  · intro p hp
    obtain ⟨hC, hW⟩ := (mem_D p).mp hp
    exact (classify ⟨p.1, hC⟩ p.2 hW).1
  · rintro ⟨C, W⟩ hp ⟨E, Q⟩ hq same z hz hz'
    change C = E at same
    subst E
    obtain ⟨hC, hW⟩ := (mem_D (C, W)).mp hp
    obtain ⟨_, hQ⟩ := (mem_D (C, Q)).mp hq
    by_contra ne
    exact Set.disjoint_left.mp (apart ⟨C, hC⟩ hW hQ (fun eq => ne (congrArg (Prod.mk C) eq))) hz hz'
  · intro C hC z hz
    have zw : z ∈ ⋃₀ Parts ⟨C, hC⟩ := by
      rw [cover ⟨C, hC⟩]
      exact hz
    obtain ⟨W, hW, hzW⟩ := Set.mem_sUnion.mp zw
    exact ⟨W, (mem_D (C, W)).mpr ⟨hC, hW⟩, hzW⟩
  · rintro ⟨C, W⟩ hp notSaved
    obtain ⟨hC, hW⟩ := (mem_D (C, W)).mp hp
    have reg := rings.regular C hC
    obtain ⟨whole, moving | ⟨constant, keep | gap⟩⟩ := classify ⟨C, hC⟩ W hW
    · obtain ⟨z, hz, moves, eq⟩ := moving
      change short (moved (change G J r.R V) (edges C (part C W))) (s * C.len)
      rw [eq]
      intro n a trace
      cases n with
      | zero => exact Nat.zero_le _
      | succ n =>
        obtain ⟨startFinish, projected⟩ := (proj.walks _ n _ _ (follows_journey trace)).exists
        obtain ⟨old, oldTrace, _, _⟩ := journey_run projected.2.2
        exact (moving_strip reg hz moves _ old oldTrace).trans (Nat.sub_le _ _)
    · exact (notSaved (transport_clock reg whole tr bnd t (rings.inside C hC) constant keep)).elim
    · have shorter : short (moved (change G J r.R V) (piece (C, W))) C.len :=
        broken_strip reg (fun _ hx => hx.1) proj gap
      have enough : C.len ≤ s * C.len := by
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right C.len (Nat.zero_lt_of_lt C.shift.isLt)
      exact fun n a trace => (shorter n a trace).trans enough
  · change (allSlices : Set (Slice s)).ncard ≤ _
    rw [Set.ncard_coe_finset]
    calc
      allSlices.card ≤ ∑ C ∈ rings.finite.toFinset, (slices C).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ C ∈ rings.finite.toFinset, (6 * (strip_hits C A.U partition).ncard + 1) := by
        apply Finset.sum_le_sum
        intro C hC
        have member := rings.finite.mem_toFinset.mp hC
        simp only [slices, dif_pos member]
        refine Finset.card_image_le.trans ?_
        rw [← Set.ncard_eq_toFinset_card _ (finite ⟨C, member⟩)]
        exact count ⟨C, member⟩
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.nsmul_eq_mul,
          Nat.mul_one, ← Set.ncard_eq_toFinset_card R rings.finite]

end Lax610153Proofs
