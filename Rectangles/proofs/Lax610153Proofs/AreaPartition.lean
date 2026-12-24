import Lax610153.Panels
import Lax610153Proofs.SectorTiles

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines Lax610153.Regions
open Lax610153.Extensions Lax610153.Lines Lax610153.Tiling Lax610153.Mixed
open Lax610153.Rotate Lax610153.Sectors Lax610153.Groups Lax610153.Atlas
open Lax610153.Patterns Lax610153.Panels Lax610153.Orders

variable {B : Cell} {D M : Set Rod} {E : Set Stroke}
variable {F : Finset Cell} {L : Cell → Labels} {U : Set (Set Cell)}

private theorem area_interior_tile {C : Set Cell} {R : Cell} (hR : R ∈ C) :
    openBox R ⊆ interior (area C) := by
  refine interior_maximal ?_ (isOpen_Ioo.prod isOpen_Ioo)
  intro p hp
  exact Set.mem_iUnion₂.mpr ⟨R, hR, Set.Ioo_subset_Icc_self hp.1,
    Set.Ioo_subset_Icc_self hp.2⟩

/-- A partition of the tiles into connected blocks gives a geometric grouping. -/
theorem area_partition (c : Plan B D M E F L) (fu : U.Finite)
    (ne : ∀ C ∈ U, C.Nonempty) (part : ⋃₀ U = (F : Set Cell))
    (disj : U.PairwiseDisjoint id) (con : ∀ C ∈ U, IsConnected (area C)) :
    Grouping B (walls B D E) F U := by
  classical
  have tile {C : Set Cell} (hC : C ∈ U) {R : Cell} (hR : R ∈ C) :
      Tile B (walls B D E) R := by
    apply (c.tiles R).mp
    rw [← Finset.mem_coe, ← part]
    exact Set.mem_sUnion_of_mem hR hC
  have finiteBlock {C : Set Cell} (hC : C ∈ U) : C.Finite :=
    F.finite_toSet.subset fun R hR => (c.tiles R).mpr (tile hC hR)
  have tiling := extended_tiling c.size c.diagram c.done
  refine ⟨fu, ne, part, disj, ?_, ?_, ?_, ?_, ?_, con⟩
  · intro C hC
    let := (finiteBlock hC).fintype
    let e := (Fintype.equivFin ↥C).symm
    refine ⟨Fintype.card ↥C, fun i => e i, fun i => (tile hC (e i).2).size, ?_⟩
    ext p
    constructor
    · intro hp
      obtain ⟨R, hR, hpR⟩ := Set.mem_iUnion₂.mp hp
      exact Set.mem_iUnion.mpr ⟨e.symm ⟨R, hR⟩, by simpa only [Equiv.apply_symm_apply] using hpR⟩
    · intro hp
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
      exact Set.mem_iUnion₂.mpr ⟨e i, (e i).2, hi⟩
  · intro C hC p hp
    obtain ⟨R, hR, hpR⟩ := Set.mem_iUnion₂.mp hp
    exact (tile hC hR).inside hpR
  · intro p hp
    obtain ⟨R, hR, hpR⟩ := tiling.cover p hp
    have inUnion : R ∈ ⋃₀ U := part.symm ▸ (c.tiles R).mpr hR
    obtain ⟨C, hC, hRC⟩ := Set.mem_sUnion.mp inUnion
    exact ⟨C, hC, Set.mem_iUnion₂.mpr ⟨R, hRC, hpR⟩⟩
  · intro C hC K hK diff
    refine Set.disjoint_left.mpr ?_
    intro p hpC hpK
    obtain ⟨R, hRC, hpR⟩ := Set.mem_iUnion₂.mp (interior_subset hpC)
    have tR := tile hC hRC
    have hclose : p ∈ closure (openBox R) := by
      rw [openBox, closure_prod_eq, closure_Ioo tR.size.1.ne, closure_Ioo tR.size.2.ne]
      exact hpR
    obtain ⟨q, hqK, hqR⟩ := mem_closure_iff.mp hclose _ isOpen_interior hpK
    obtain ⟨S, hSK, hqS⟩ := Set.mem_iUnion₂.mp (interior_subset hqK)
    have tS := tile hK hSK
    have separate : R ≠ S := by
      rintro rfl
      exact Set.disjoint_left.mp (disj hC hK diff) hRC hSK
    have innerS : q ∈ openBox S := by
      by_contra hout
      exact Set.disjoint_left.mp tR.empty hqR (tS.sides ⟨hqS, hout⟩)
    exact Set.disjoint_left.mp (tiling.disjoint tR tS separate) hqR innerS
  · intro C hC p hp
    have closed : IsClosed (area C) :=
      (finiteBlock hC).isClosed_biUnion fun _ _ => isClosed_Icc.prod isClosed_Icc
    rw [frontier, closed.closure_eq] at hp
    obtain ⟨R, hRC, hpR⟩ := Set.mem_iUnion₂.mp hp.1
    exact (tile hC hRC).sides ⟨hpR, fun hOpen => hp.2 (area_interior_tile hRC hOpen)⟩

end Lax610153Proofs
