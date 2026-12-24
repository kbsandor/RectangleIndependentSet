import Lax610153Proofs.ComponentMarks
import Lax610153Proofs.StripPartition

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.Regions Lax610153.Groups Lax610153.Predecessor
open Lax610153.Versions (Record)
open Lax610153.StripSchedule Lax610153.WholeStrips

/-- The next-scale component marks for one version. Strip interiors
are disjoint, so taking the union preserves the unique mark in every
component. The charge counts the actual rows of the version. -/
theorem next_marks {B : Cell} {A : Source B} {m s : ℕ} {r : Record A m s}
    {X : Sheet m s} (hs : 0 < s) (h : presents r X) (v : Fin m)
    {Z : Set ℝ} (count : Z.Countable) :
    ∃ M : Finset Point, M.card ≤ 2 * Q r X ∧
      (∀ p ∈ M, p ∈ interior (boxSet B) ∧ p.1 ∉ Z ∧ p.2 ∉ Z) ∧
      (∀ p ∈ M, ∃ i ∈ members X v, p ∈ interior (zone A i)) ∧
      ∀ i ∈ members X v, ∀ x ∈ interior (zone A i),
        ∃! p, p ∈ M ∧ p ∈ connectedComponentIn (interior (zone A i)) x := by
  classical
  let F := (members_finite h v).toFinset
  obtain ⟨cover, apart⟩ := whole_partition h v
  have make (i : Index s) (hi : i ∈ members X v) := component_marks r
    (whole_state h hi) (whole_intervals h hi) count
  choose! marks cost generic unique using make
  let M := F.biUnion marks
  have each (i : Index s) (hi : i ∈ F) : (marks i).card ≤ 2 * rows i :=
    cost i ((members_finite h v).mem_toFinset.mp hi)
  have size : M.card ≤ 2 * Q r X := by
    calc
      _ ≤ ∑ i ∈ F, (marks i).card := Finset.card_biUnion_le
      _ ≤ ∑ i ∈ F, 2 * rows i := Finset.sum_le_sum each
      _ = 2 * ∑ i ∈ F, rows i := (Finset.mul_sum ..).symm
      _ ≤ 2 * Q r X := Nat.mul_le_mul_left _ (rows_le_Q hs h v)
  have locate (p : Point) (hp : p ∈ M) :
      ∃ i ∈ members X v, p ∈ marks i := by
    obtain ⟨i, hi, part⟩ := Finset.mem_biUnion.mp hp
    exact ⟨i, (members_finite h v).mem_toFinset.mp hi, part⟩
  refine ⟨M, size, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, hi, part⟩ := locate p hp
    obtain ⟨inside, xAvoid, yAvoid⟩ := generic i hi p part
    have sub : zone A i ⊆ boxSet B := by
      rw [← cover]
      exact fun q hq => Set.mem_iUnion₂.mpr ⟨i, hi, hq⟩
    exact ⟨interior_mono sub inside, xAvoid, yAvoid⟩
  · intro p hp
    obtain ⟨i, hi, part⟩ := locate p hp
    exact ⟨i, hi, (generic i hi p part).1⟩
  · intro i hi x hx
    obtain ⟨p, ⟨hp, component⟩, one⟩ := unique i hi x hx
    have global : p ∈ M := Finset.mem_biUnion.mpr
      ⟨i, (members_finite h v).mem_toFinset.mpr hi, hp⟩
    refine ⟨p, ⟨global, component⟩, ?_⟩
    rintro q ⟨hq, qComponent⟩
    obtain ⟨j, hj, qMarked⟩ := locate q hq
    have qi := connectedComponentIn_subset _ _ qComponent
    have qj := (generic j hj q qMarked).1
    have eq : j = i := by
      by_contra ne
      exact Set.disjoint_left.mp (apart hj hi ne) qj qi
    exact one q ⟨eq ▸ qMarked, qComponent⟩

end Lax610153Proofs
