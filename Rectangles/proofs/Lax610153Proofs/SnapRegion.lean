import Lax610153Proofs.SnapAxis
import Lax610153Proofs.CoarseGrid
import Lax610153Proofs.AxisRegions
import Lax610153Proofs.Frame
import Lax610153Proofs.Comparison

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open scoped Classical

open Lax610153.GridDescriptions Lax610153.Dissection

private theorem fixed_frame {n : ℕ} (g h : ℝ ≃o ℝ)
    (fx : ∀ i : ℤ, -1 ≤ i → i ≤ 2*(n:ℤ) → g (i:ℝ) = i)
    (fy : ∀ i : ℤ, -1 ≤ i → i ≤ 2*(n:ℤ) → h (i:ℝ) = i) :
    axisMap g h '' frame n = frame n := by
  have xl := fx (-1) le_rfl (by omega)
  have yl := fy (-1) le_rfl (by omega)
  have xh := fx (2*n) (by omega) le_rfl
  have yh := fy (2*n) (by omega) le_rfl
  norm_num at xl yl xh yh
  simpa [boxSet,frame,xl,yl,xh,yh] using
    axis_box_image g h ⟨⟨-1, 2*n⟩, ⟨-1, 2*n⟩⟩

private theorem fixed_rank {n : ℕ} (a : Bool) (B : Fin n → Box ℚ) (g h : ℝ ≃o ℝ)
    (fx : ∀ i : ℤ, -1 ≤ i → i ≤ 2*(n:ℤ) → g (i:ℝ) = i)
    (fy : ∀ i : ℤ, -1 ≤ i → i ≤ 2*(n:ℤ) → h (i:ℝ) = i) (i : Fin n) :
    axisMap g h '' closed (rankBox a B i) = closed (rankBox a B i) := by
  let R := rankBox a B i
  have bound {u : ℝ ≃o ℝ} (f : ∀ t : ℤ, -1 ≤ t → t ≤ 2*(n:ℤ) → u (t:ℝ) = t)
      (j : ℕ) (lt : j < 2*n) : u (j:ℝ) = j := by
    simpa using f j (by omega) (by omega)
  have xl := bound fx R.x.lo (endpoint_bound a (fun j => (B j).x) (i,false))
  have xh := bound fx R.x.hi (endpoint_bound a (fun j => (B j).x) (i,true))
  have yl := bound fy R.y.lo (endpoint_bound a (fun j => (B j).y) (i,false))
  have yh := bound fy R.y.hi (endpoint_bound a (fun j => (B j).y) (i,true))
  change axisMap g h '' closed R = closed R
  simpa [boxSet,closed,xl,xh,yl,yh] using
    axis_box_image g h ⟨⟨R.x.lo, R.x.hi⟩, ⟨R.y.lo, R.y.hi⟩⟩

/-- Move only the free coordinates. This preserves all incidences at
point contacts, the frame and every ranked input rectangle. -/
theorem snap_region {n : ℕ} (a : Bool) (B : Fin n → Box ℚ) {P : Region}
    (reg : IsRegion P) (within : P ⊆ frame n) (sz : sides P ≤ n) :
    ∃ U ⊆ cells n, sides (mosaic (coord n) (coord n) U) = sides P ∧
      inside (rankBox a B) (mosaic (coord n) (coord n) U) = inside (rankBox a B) P := by
  let C := (corners_finite reg).toFinset
  have small : C.card ≤ n := by
    rwa [sides,Set.ncard_eq_toFinset_card _ (corners_finite reg)] at sz
  obtain ⟨g,fx,dx⟩ := snap_axis n (C.image (fun z => z.1.1)) (Finset.card_image_le.trans small)
  obtain ⟨h,fy,dy⟩ := snap_axis n (C.image (fun z => z.1.2)) (Finset.card_image_le.trans small)
  have sub : axisMap g h '' P ⊆ frame n :=
    (Set.image_mono (f := axisMap g h) within).trans (fixed_frame g h fx fy).subset
  have corn : ∀ z ∈ corners (axisMap g h '' P),
      ∃ p : Site, node (coord n) (coord n) p = z.1 := by
    rw [axis_corners]
    rintro _ ⟨z,hz,rfl⟩
    have mem : z ∈ C := Set.Finite.mem_toFinset _ |>.mpr hz
    obtain ⟨i,ix⟩ := dx z.1.1 (Finset.mem_image.mpr ⟨z,mem,rfl⟩)
    obtain ⟨j,jy⟩ := dy z.1.2 (Finset.mem_image.mpr ⟨z,mem,rfl⟩)
    exact ⟨(i,j), Prod.ext ix jy⟩
  obtain ⟨U,hu,eq⟩ := coarse_grid ((axis_region_iff g h P).mpr reg) sub corn
  refine ⟨U,hu,?_⟩
  rw [eq,axis_sides]
  refine ⟨rfl,?_⟩
  ext i
  rw [mem_inside,mem_inside,← axis_image_interior,← fixed_rank a B g h fx fy i]
  exact (Set.image_subset_image_iff (axisMap g h).injective).trans
    (by rw [fixed_rank a B g h fx fy])

end Lax610153Proofs
