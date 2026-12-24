import Lax610153.SegmentTrees
import Lax610153Proofs.AxisRegions

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.SegmentTrees

/-- Increasing axis changes carry a region tree to its image with the
same boundary budget, including all the leaf regions. -/
theorem axis_tree {W : ℕ} {P : Region} {V : Set Region}
    (g h : ℝ ≃o ℝ) (t : RegionTree W P V) :
    RegionTree W (axisMap g h '' P) ((fun Q : Region => axisMap g h '' Q) '' V) := by
  classical
  let φ (Q : Region) : Region := axisMap g h '' Q
  have injective : Function.Injective φ := Set.image_injective.mpr (axisMap g h).injective
  change RegionTree W (φ P) (φ '' V)
  induction t with
  | leaf P reg budget =>
    rw [Set.image_singleton]
    exact .leaf _ ((axis_region_iff g h P).mpr reg) ((axis_sides g h P).symm ▸ budget)
  | split P children V reg ne cover apart budget _ ih =>
    let children' := children.image φ
    let V' (Q : Region) := φ '' V (axisMap g h ⁻¹' Q)
    have atChild (Q : Region) : V' (φ Q) = φ '' V Q := by
      unfold V' φ
      rw [Set.preimage_image_eq _ (axisMap g h).injective]
    have leaves : (⋃ Q ∈ children', V' Q) = φ '' (⋃ Q ∈ children, V Q) := by
      ext R
      constructor
      · intro hR
        obtain ⟨Q, hQ, hR⟩ := Set.mem_iUnion₂.mp hR
        obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hQ
        rw [atChild] at hR
        obtain ⟨L, hL, rfl⟩ := hR
        exact ⟨L, Set.mem_iUnion₂.mpr ⟨K, hK, hL⟩, rfl⟩
      · rintro ⟨L, hL, rfl⟩
        obtain ⟨K, hK, hL⟩ := Set.mem_iUnion₂.mp hL
        exact Set.mem_iUnion₂.mpr ⟨φ K, Finset.mem_image_of_mem _ hK, (atChild K).symm ▸
          (show φ L ∈ φ '' V K from ⟨L, hL, rfl⟩)⟩
    rw [← leaves]
    refine .split (φ P) children' V' ((axis_region_iff g h P).mpr reg)
      (ne.image φ) ?_ ?_ ?_ ?_
    · change (⋃ Q ∈ children', Q) = φ P
      rw [← cover]
      change (⋃ Q ∈ children', Q) = axisMap g h '' (⋃ K ∈ children, K)
      rw [Set.image_iUnion₂]
      ext p
      constructor
      · intro hp
        obtain ⟨Q, hQ, hp⟩ := Set.mem_iUnion₂.mp hp
        obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hQ
        exact Set.mem_iUnion₂.mpr ⟨K, hK, hp⟩
      · intro hp
        obtain ⟨K, hK, hp⟩ := Set.mem_iUnion₂.mp hp
        exact Set.mem_iUnion₂.mpr ⟨φ K, Finset.mem_image_of_mem _ hK, hp⟩
    · intro A hA B hB ne
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hB
      apply Set.disjoint_left.mpr
      intro p hp hq
      change p ∈ interior (axisMap g h '' C) at hp
      change p ∈ interior (axisMap g h '' D) at hq
      rw [← axis_image_interior] at hp hq
      obtain ⟨x, hx, rfl⟩ := hp
      obtain ⟨y, hy, same⟩ := hq
      have eq : y = x := (axisMap g h).injective same
      exact Set.disjoint_left.mp (apart hC hD (fun e => ne (congrArg φ e))) hx (eq ▸ hy)
    · change sides (axisMap g h '' P) + (∑ Q ∈ children.image φ, sides Q) ≤ W
      rw [axis_sides, Finset.sum_image (fun _ _ _ _ eq => injective eq)]
      simpa only [φ, axis_sides] using budget
    · intro Q hQ
      obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hQ
      rw [atChild]
      exact ih K hK

end Lax610153Proofs
