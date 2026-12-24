import Lax610153.Fragments
import Lax610153Proofs.AreaPartition

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines Lax610153.Regions
open Lax610153.Extensions Lax610153.Lines Lax610153.Tiling Lax610153.Mixed
open Lax610153.Rotate Lax610153.Sectors Lax610153.Groups Lax610153.Atlas
open Lax610153.Patterns Lax610153.Panels Lax610153.Orders Lax610153.Arms

variable {B R : Cell} {D M : Set Rod} {E : Set Stroke}
variable {F : Finset Cell} {L : Cell → Labels} {C : Set Cell} {p : Point}

/-- An interior frame point is interior to a block if all its incident tiles
belong to that block. -/
theorem area_inside (c : Plan B D M E F L) (hp : p ∈ openBox B)
    (all : ∀ R ∈ F, p ∈ boxSet R → R ∈ C) : p ∈ interior (area C) := by
  classical
  let outside : Set Cell := (F : Set Cell) \ C
  have fin : outside.Finite := F.finite_toSet.subset Set.sdiff_subset
  have closed : IsClosed (area outside) :=
    fin.isClosed_biUnion fun _ _ => isClosed_Icc.prod isClosed_Icc
  have avoids : p ∉ area outside := by
    intro h
    obtain ⟨R, hR, hpR⟩ := Set.mem_iUnion₂.mp h
    exact hR.2 (all R hR.1 hpR)
  have allowed : openBox B ∩ (area outside)ᶜ ⊆ area C := by
    intro q hq
    obtain ⟨R, ht, hqR⟩ := (extended_tiling c.size c.diagram c.done).cover q
      ⟨Set.Ioo_subset_Icc_self hq.1.1, Set.Ioo_subset_Icc_self hq.1.2⟩
    have hRC : R ∈ C := by
      by_contra no
      exact hq.2 (Set.mem_iUnion₂.mpr ⟨R, ⟨(c.tiles R).mpr ht, no⟩, hqR⟩)
    exact Set.mem_iUnion₂.mpr ⟨R, hRC, hqR⟩
  exact interior_maximal allowed ((isOpen_Ioo.prod isOpen_Ioo).inter closed.isOpen_compl) ⟨hp, avoids⟩

/-- Every tile incident to an interior point of a block belongs to the block. -/
theorem area_incident (c : Plan B D M E F L) (sub : C ⊆ (F : Set Cell))
    (hp : p ∈ interior (area C)) (hr : R ∈ F) (pr : p ∈ boxSet R) : R ∈ C := by
  classical
  have tR := (c.tiles R).mp hr
  have close : p ∈ closure (openBox R) := by
    rw [openBox, closure_prod_eq, closure_Ioo tR.size.1.ne, closure_Ioo tR.size.2.ne]
    exact pr
  obtain ⟨q, hqC, hqR⟩ := mem_closure_iff.mp close _ isOpen_interior hp
  obtain ⟨S, hSC, hqS⟩ := Set.mem_iUnion₂.mp (interior_subset hqC)
  by_contra no
  have tS := (c.tiles S).mp (sub hSC)
  have diff : R ≠ S := fun eq => no (eq.symm ▸ hSC)
  have inner : q ∈ openBox S := by
    by_contra hout
    exact Set.disjoint_left.mp tR.empty hqR (tS.sides ⟨hqS, hout⟩)
  exact Set.disjoint_left.mp (tiles_disjoint B (walls B D E) tR tS diff) hqR inner

end Lax610153Proofs
