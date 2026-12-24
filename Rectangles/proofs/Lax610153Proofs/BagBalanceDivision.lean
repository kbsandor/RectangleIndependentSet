import Lax610153Proofs.GroupDivision
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Simultaneous division and interior samples of all swept groups
-/

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.Regions Lax610153.Groups
open Lax610153.Spines Lax610153.SegmentTrees Lax610153.GroupSweep
open scoped Classical

/-- Divide each swept group independently. Disjoint group interiors ensure
that each mark pays for cuts in at most one group. -/
theorem group_batch {ι : Type} {S : ι → Segment} {B : Cell} {V : Finset ι}
    {k d G : ℕ} {F : Finset Region} (pack : Packed B S V k d F)
    (hk : 1 ≤ k) (hG : 1 ≤ G) :
    ∃ Z : Set ℝ, Z.Countable ∧ ∀ M : Finset Point,
      (∀ p ∈ M, p.1 ∉ Z ∧ p.2 ∉ Z) →
      ∃ (u : ℕ) (W : Region → Finset Region) (E : Finset ι),
        G*u ≤ M.card ∧ E.card ≤ k*d*u ∧ (∑ P ∈ F, (W P).card) ≤ u+F.card ∧
        ∀ P ∈ F, (⋃ T ∈ W P, T) = P ∧
          (∀ T ∈ W P, IsRegion T ∧ sides T ≤ 8*k^2 ∧
            (M.filter (· ∈ interior T)).card < G) ∧
          RegionTree (192*k^2) P (W P : Set Region) ∧
          (∀ i ∈ V, i ∉ E → points (S i) ⊆ interior P →
            ∃ T ∈ W P, points (S i) ⊆ interior T) := by
  classical
  choose! exceptional exceptionalCount localDivide using
    fun P hP => group_division (pack.sweep P hP) hk hG
  let Z := ⋃ P ∈ F, exceptional P
  have count : Z.Countable := F.finite_toSet.countable.biUnion exceptionalCount
  refine ⟨Z, count, ?_⟩
  intro M generic
  let marks (P : Region) := M.filter (· ∈ interior P)
  have good (P : Region) (hP : P ∈ F) : ∀ p ∈ marks P,
      p ∈ interior P ∧ p.1 ∉ exceptional P ∧ p.2 ∉ exceptional P := by
    intro p hp
    obtain ⟨pM, inside⟩ := Finset.mem_filter.mp hp
    exact ⟨inside,
      fun hit => (generic p pM).1 (Set.mem_iUnion₂.mpr ⟨P, hP, hit⟩),
      fun hit => (generic p pM).2 (Set.mem_iUnion₂.mpr ⟨P, hP, hit⟩)⟩
  choose! cuts W bad cert using fun P hP => localDivide P hP (marks P) (good P hP)
  let u := ∑ P ∈ F, cuts P
  let E := F.biUnion bad
  have marksApart : (F : Set Region).PairwiseDisjoint marks := by
    intro P hP Q hQ distinct
    exact Finset.disjoint_left.mpr fun _ hp hq =>
      Set.disjoint_left.mp (pack.apart hP hQ distinct)
        (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
  have markSum : (∑ P ∈ F, (marks P).card) ≤ M.card := by
    rw [← Finset.card_biUnion marksApart]
    apply Finset.card_le_card
    intro p hp
    obtain ⟨P, _, localMark⟩ := Finset.mem_biUnion.mp hp
    exact (Finset.mem_filter.mp localMark).1
  have cutCost : G*u ≤ M.card := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun P hP => (cert P hP).1).trans markSum
  have lossCost : E.card ≤ k*d*u := by
    rw [Finset.mul_sum]
    exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun P hP => (cert P hP).2.1)
  have slabCount : (∑ P ∈ F, (W P).card) ≤ u+F.card := by
    calc
      _ ≤ ∑ P ∈ F, (cuts P + 1) := Finset.sum_le_sum fun P hP => (cert P hP).2.2.1
      _ = u + F.card := by simp [Finset.sum_add_distrib, u]
  refine ⟨u, W, E, cutCost, lossCost, slabCount, ?_⟩
  intro P hP
  obtain ⟨_, _, _, cover, _, slabs, tree, safe⟩ := cert P hP
  refine ⟨cover, ?_, tree, ?_⟩
  · intro T hT
    obtain ⟨reg, width, small⟩ := slabs T hT
    have sub : interior T ⊆ interior P := by
      apply interior_mono
      rw [← cover]
      exact Set.subset_iUnion₂ (s := fun Q _ => Q) T hT
    have same : (marks P).filter (· ∈ interior T) = M.filter (· ∈ interior T) := by
      ext p
      simp only [marks, Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, sub h.2⟩, h.2⟩⟩
    exact ⟨reg, width, same ▸ small⟩
  · intro i hV away inside
    exact safe i hV (fun h => away (Finset.mem_biUnion.mpr ⟨P, hP, h⟩)) inside

/-- A single generic mark can be chosen inside each connected group. -/
theorem group_samples {ι : Type} {S : ι → Segment} {B : Cell} {V : Finset ι}
    {k d : ℕ} {F : Finset Region} (pack : Packed B S V k d F)
    {Z : Set ℝ} (count : Z.Countable) :
    ∃ M : Finset Point, M.card ≤ F.card ∧
      (∀ Q ∈ F, ∃ p ∈ M, p ∈ interior Q) ∧
      ∀ p ∈ M, p.1 ∉ Z ∧ p.2 ∉ Z := by
  classical
  have dense : Dense (Zᶜ ×ˢ Zᶜ) := (count.dense_compl ℝ).prod (count.dense_compl ℝ)
  have sampleAt (Q : Region) (hQ : Q ∈ F) :
      ∃ p : Point, p ∈ interior Q ∧ p.1 ∉ Z ∧ p.2 ∉ Z := by
    obtain ⟨p, inner, outer⟩ := dense_iff_inter_open.mp dense _ isOpen_interior
      (pack.connected Q hQ).nonempty
    exact ⟨p, inner, outer.1, outer.2⟩
  choose! sample sampleData using sampleAt
  let M := F.image sample
  refine ⟨M, Finset.card_image_le, ?_, ?_⟩
  · intro Q hQ
    exact ⟨sample Q, Finset.mem_image_of_mem _ hQ, (sampleData Q hQ).1⟩
  · intro p h
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp h
    exact (sampleData Q hQ).2

end Lax610153Proofs
