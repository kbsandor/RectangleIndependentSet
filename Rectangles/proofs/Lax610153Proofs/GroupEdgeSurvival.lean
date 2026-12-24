import Lax610153Proofs.GroupEdge
import Lax610153Proofs.FreeBands

/-!
# Strict containment after group-boundary charges
-/

namespace Lax610153Proofs

open Lax610153.Definitions Lax610153.Ranking Lax610153.Regions
open Lax610153.PlanarBags Lax610153.Spines Lax610153.SweepCharges

/-- After paying for the eliminated tiles' frontiers, each surviving free
segment lies inside one group. Crossings of erased boundaries within the group
are allowed. -/
theorem group_boundary_survivors {V : Finset Region} {B : Box ℝ}
    (reg : ∀ T ∈ V, IsRegion T) (cover : (⋃ T ∈ V, T) = boxSet B)
    (apart : (V : Set Region).PairwiseDisjoint interior) (R : Finset ↥V)
    (groups : Finset (Finset ↥V)) (allTiles : ∀ a : ↥V, ∃ A ∈ groups, a ∈ A)
    (cross : ∀ A ∈ groups, ∀ ⦃a b⦄, a ∈ A → b ∉ A →
      (tileGraph V).Adj a b → a ∈ R ∨ b ∈ R)
    {ι : Type} {S : ι → Segment} {F : Finset ι} {n : ℕ}
    (free : Free S F B)
    (tileLoss : ∀ a ∈ R, ∃ J : Finset ι, J ⊆ F ∧ J.card ≤ n ∧
      ∀ i ∈ F, (points (S i) ∩ frontier a.val).Nonempty → i ∈ J) :
    ∃ J : Finset ι, J ⊆ F ∧ J.card ≤ R.card * n ∧
      ∀ i ∈ F, i ∉ J → ∃ A ∈ groups, points (S i) ⊆ interior (⋃ a ∈ A, a.val) := by
  obtain ⟨J, sub, count, charge⟩ := group_boundary_loss reg cover apart R free tileLoss
  refine ⟨J, sub, count, ?_⟩
  intro i hi safe
  obtain ⟨p, hp⟩ := segment_nonempty (S i)
  have inFrame : p ∈ boxSet B := by
    have inFrame := free.inside i hi hp
    exact ⟨Set.Ioo_subset_Icc_self inFrame.1, Set.Ioo_subset_Icc_self inFrame.2⟩
  rw [← cover] at inFrame
  obtain ⟨T, hT, hpT⟩ := Set.mem_iUnion₂.mp inFrame
  obtain ⟨A, hA, ha⟩ := allTiles ⟨T, hT⟩
  let P := ⋃ a ∈ A, a.val
  have atP : p ∈ P := Set.mem_iUnion₂.mpr ⟨⟨T, hT⟩, ha, hpT⟩
  have closedP : IsClosed P := isClosed_biUnion_finset fun a _ => region_isClosed (reg _ a.property)
  have clear : Disjoint (points (S i)) (frontier P) :=
    Set.disjoint_left.mpr fun z hz hP => safe (charge A (cross A hA) i hi ⟨z, hz, hP⟩)
  have respects := segment_strict closedP clear
  exact ⟨A, hA, respects.resolve_right fun out => Set.disjoint_left.mp out hp atP⟩

end Lax610153Proofs
