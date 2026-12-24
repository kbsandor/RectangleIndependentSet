import Lax610153.Panels
import Lax610153Proofs.ExitBound
import Lax610153Proofs.SectorTiles
import Lax610153Proofs.RimConnected

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Extensions Lax610153.Regions Lax610153.Tiling
open Lax610153.Groups Lax610153.Mixed Lax610153.Sectors Lax610153.Atlas
open Lax610153.Panels Lax610153.Orders

variable {B : Cell} {D M : Set Rod} {E : Set Stroke} {F : Finset Cell}
variable {L : Cell → Labels} {G : Set Cell}

private theorem chain_subset {C : Set Cell} (hc : C ∈ chains G (Join L)) : C ⊆ G := by
  obtain ⟨z, _, rfl⟩ := hc
  exact fun _ hx => hx.1

theorem block_partition (L : Cell → Labels) (sub : G ⊆ (F : Set Cell)) :
    (blocks F L G).Finite ∧ (∀ C ∈ blocks F L G, C.Nonempty) ∧
    ⋃₀ blocks F L G = (F : Set Cell) ∧ (blocks F L G).PairwiseDisjoint id := by
  have parts := chain_partition (G := G) (join_symmetric L)
  have hG := F.finite_toSet.subset sub
  refine ⟨(hG.image _).union (F.finite_toSet.sdiff.image _), ?_, ?_, ?_⟩
  · intro C hc
    rcases hc with ⟨z, hz, rfl⟩ | ⟨z, _, rfl⟩
    · exact ⟨z, chain_self hz⟩
    · exact Set.singleton_nonempty z
  · have singletons :
        ⋃₀ ((fun R : Cell => ({R} : Set Cell)) '' ((F : Set Cell) \ G)) =
          (F : Set Cell) \ G := by
      ext x
      simp [Set.sUnion_image]
    rw [blocks, Set.sUnion_union, parts.1, singletons, Set.union_sdiff_cancel sub]
  · intro C hc P hp ne
    rcases hc with hc | ⟨r, hr, rfl⟩
    · rcases hp with hp | ⟨s, hs, rfl⟩
      · exact parts.2 hc hp ne
      · apply Set.disjoint_left.mpr
        intro x hx hy
        obtain rfl := Set.mem_singleton_iff.mp hy
        exact hs.2 (chain_subset hc hx)
    · rcases hp with hp | ⟨s, _, rfl⟩
      · apply Set.disjoint_left.mpr
        intro x hx hy
        obtain rfl := Set.mem_singleton_iff.mp hx
        exact hr.2 (chain_subset hp hy)
      · apply Set.disjoint_left.mpr
        intro x hx hy
        obtain rfl := Set.mem_singleton_iff.mp hx
        exact ne (congrArg (fun q : Cell => ({q} : Set Cell)) (Set.mem_singleton_iff.mp hy))

theorem block_count (L : Cell → Labels) (_sub : G ⊆ (F : Set Cell)) :
    (blocks F L G).ncard ≤ (chains G (Join L)).ncard + ((F : Set Cell) \ G).ncard :=
  (Set.ncard_union_le _ _).trans
    (Nat.add_le_add_left (Set.ncard_image_le F.finite_toSet.sdiff) _)

private theorem box_at_corner {R : Cell} (size : proper R) (d : Dir) :
    corner R d ∈ boxSet R := by
  obtain ⟨x, y⟩ := d
  cases x <;> cases y <;> simp [corner, edge, boxSet, size.1.le, size.2.le]

theorem block_connected (c : Plan B D M E F L) (sub : G ⊆ (F : Set Cell)) :
    ∀ C ∈ blocks F L G, IsConnected (area C) := by
  have size {R : Cell} (hr : R ∈ F) : proper R := ((c.tiles R).mp hr).size
  have connected {R : Cell} (hr : R ∈ F) : IsConnected (boxSet R) :=
    ⟨⟨_, box_at_corner (size hr) (true, true)⟩, box_connected R⟩
  let : Std.Symm (fun i j => i ∈ G ∧ j ∈ G ∧ Join L i j) :=
    ⟨fun _ _ h => ⟨h.2.1, h.1, join_symmetric L h.2.2⟩⟩
  intro C hc
  rcases hc with ⟨z, hz, rfl⟩ | ⟨R, hr, rfl⟩
  · apply IsConnected.biUnion_of_reflTransGen ⟨z, chain_self hz⟩
      (fun _ hx => connected (sub hx.1))
    intro i hi j hj
    have path := (symm hi.2).trans hj.2
    clear hj
    induction path with
    | refl => exact .refl
    | @tail u v prior step ih =>
      have hu : u ∈ chain G (Join L) z := ⟨step.1, hi.2.trans prior⟩
      obtain ⟨_, d, e, _, _, eq⟩ := step.2.2
      have hUv : (boxSet u ∩ boxSet v).Nonempty :=
        ⟨corner u d, box_at_corner (size (sub step.1)) d,
          eq.symm ▸ box_at_corner (size (sub step.2.1)) e⟩
      exact ih.tail ⟨hUv, hu⟩
  · simpa only [area, Set.biUnion_singleton] using connected hr.1

end Lax610153Proofs
