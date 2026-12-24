import Lax610153.GridDescriptions
import Lax610153Proofs.GridBlocks
import Lax610153Proofs.BoundaryNet
import Lax610153Proofs.CornerProjection
import Lax610153Proofs.RegionGrid

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.CellGrid
open Lax610153.GridIndex Lax610153.GridDescriptions Lax610153.PlaneNet
open scoped Classical

private theorem frontier_axes {P : Region} {n : ℕ} (reg : IsRegion P)
    (corn : ∀ z ∈ corners P, ∃ p : Site, node (coord n) (coord n) p = z.1) :
    ∀ z ∈ frontier P, (∃ i : ℤ, z.1 = coord n i) ∨ (∃ j : ℤ, z.2 = coord n j) := by
  obtain ⟨f,g,W,hf,hg,rfl⟩ := region_grid reg
  have horizontal (p : Site) (he : hor W p) :
      ∀ z ∈ Set.uIcc (node f g p) (node f g (east p)), ∃ j : ℤ, z.2 = coord n j := by
    have diff : ¬ (quadrant (mosaic f g W) (node f g p) true true ↔
        quadrant (mosaic f g W) (node f g p) true false) := by
      rw [cell_quadrant hf hg,cell_quadrant hf hg]
      exact he
    obtain ⟨corner,atCorner,same⟩ := (corner_projection reg (node f g p)).2 ⟨true,diff⟩
    obtain ⟨q,eq⟩ := corn corner atCorner
    intro z on
    rw [horizontal_edge_eq hf] at on
    exact ⟨q.2,(Set.mem_singleton_iff.mp on.2).trans
      (same.symm.trans (congrArg Prod.snd eq).symm)⟩
  have vertical (p : Site) (he : ver W p) :
      ∀ z ∈ Set.uIcc (node f g p) (node f g (north p)), ∃ i : ℤ, z.1 = coord n i := by
    have diff : ¬ (quadrant (mosaic f g W) (node f g p) true true ↔
        quadrant (mosaic f g W) (node f g p) false true) := by
      rw [cell_quadrant hf hg,cell_quadrant hf hg]
      exact he
    obtain ⟨corner,atCorner,same⟩ := (corner_projection reg (node f g p)).1 ⟨true,diff⟩
    obtain ⟨q,eq⟩ := corn corner atCorner
    intro z on
    rw [vertical_edge_eq hg] at on
    exact ⟨q.1,(Set.mem_singleton_iff.mp on.1).trans
      (same.symm.trans (congrArg Prod.fst eq).symm)⟩
  intro z hz
  rw [← boundary_lines hf hg W] at hz
  obtain ⟨p,q,e,on⟩ := hz
  rcases e with ⟨h,rfl⟩ | ⟨h,rfl⟩ | ⟨h,rfl⟩ | ⟨h,rfl⟩
  · exact Or.inr (horizontal p h z on)
  · exact Or.inr (horizontal q h z (by rwa [Set.uIcc_comm]))
  · exact Or.inl (vertical p h z on)
  · exact Or.inl (vertical q h z (by rwa [Set.uIcc_comm]))

private theorem no_grid_coordinate {n : ℕ} {i j : ℤ} {x : ℝ}
    (hx : x ∈ Set.Ioo (coord n i) (coord n (i+1))) : x ≠ coord n j := by
  rintro rfl
  have lo := (coord_mono n).lt_iff_lt.mp hx.1
  have hi := (coord_mono n).lt_iff_lt.mp hx.2
  omega

/-- A finite rectangle region in the frame is a union of standard
grid cells whenever its actual corner positions lie on that grid. -/
theorem coarse_grid {P : Region} {n : ℕ} (reg : IsRegion P) (inF : P ⊆ frame n)
    (corn : ∀ z ∈ corners P, ∃ p : Site, node (coord n) (coord n) p = z.1) :
    ∃ U ⊆ cells n, mosaic (coord n) (coord n) U = P := by
  let cell (p : Site) := boxSet (square (coord n) (coord n) p)
  let U := (cells n).filter fun p => cell p ⊆ P
  have closed := region_isClosed reg
  have cellRegular (p : Site) : closure (interior (cell p)) = cell p :=
    box_regular (proper_square (coord_mono n) (coord_mono n) p)
  have full (p : Site) (hit : (interior (cell p) ∩ P).Nonempty) : cell p ⊆ P := by
    have absent {z : Point} (hz : z ∈ interior (cell p)) : z ∉ frontier P := by
      intro hr
      have inner : z.1 ∈ Set.Ioo (coord n p.1) (coord n (p.1+1)) ∧
          z.2 ∈ Set.Ioo (coord n p.2) (coord n (p.2+1)) := by
        simpa only [cell,boxSet,interior_prod_eq,interior_Icc,Set.mem_prod,square] using hz
      rcases frontier_axes reg corn z hr with ⟨i,eq⟩ | ⟨j,eq⟩
      · exact no_grid_coordinate inner.1 eq
      · exact no_grid_coordinate inner.2 eq
    have cover : interior (cell p) ⊆ interior P ∪ Pᶜ := by
      intro z hz
      by_cases inP : z ∈ P
      · exact Or.inl (by
          by_contra out
          exact absent hz ⟨subset_closure inP,out⟩)
      · exact Or.inr inP
    have sep : Disjoint (interior P) Pᶜ :=
      Set.disjoint_left.mpr fun _ h no => no (interior_subset h)
    have conn : IsPreconnected (interior (cell p)) := by
      change IsPreconnected (interior (boxSet (square (coord n) (coord n) p)))
      rw [boxSet,interior_prod_eq,interior_Icc,interior_Icc]
      exact isPreconnected_Ioo.prod isPreconnected_Ioo
    rcases IsPreconnected.subset_or_subset isOpen_interior closed.isOpen_compl sep cover conn
      with within | away
    · rw [← cellRegular p]
      exact closure_minimal (within.trans interior_subset) closed
    · obtain ⟨z,hz,hP⟩ := hit
      exact (away hz hP).elim
  refine ⟨U,Finset.filter_subset _ _,Set.Subset.antisymm ?_ ?_⟩
  · intro z hz
    obtain ⟨p,hp,atCell⟩ := Set.mem_iUnion₂.mp hz
    exact (Finset.mem_filter.mp hp).2 atCell
  · have near : interior P ⊆ mosaic (coord n) (coord n) U := by
      intro z hz
      have atFrame := inF (interior_subset hz)
      rw [← frame_cells n] at atFrame
      obtain ⟨p,hp,atCell⟩ := Set.mem_iUnion₂.mp atFrame
      have zCl : z ∈ closure (interior (cell p)) := (cellRegular p).symm ▸ atCell
      obtain ⟨w,within,pCell⟩ := mem_closure_iff.mp zCl _ isOpen_interior hz
      have inU : p ∈ U := Finset.mem_filter.mpr ⟨hp,full p ⟨w,pCell,interior_subset within⟩⟩
      exact Set.mem_iUnion₂.mpr ⟨p,inU,atCell⟩
    calc
      P = closure (interior P) := (region_closure_interior reg).symm
      _ ⊆ mosaic (coord n) (coord n) U :=
        closure_minimal near (region_isClosed (mosaic_region (coord_mono n) (coord_mono n) U))

end Lax610153Proofs
