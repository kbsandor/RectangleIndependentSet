import Lax610153.BoundaryRays
import Lax610153Proofs.CornerProjection
import Lax610153Proofs.GridFrontier

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.CellGrid Lax610153.BoundaryRays

private theorem offset_axis_interval {f : ℤ → ℝ} (hf : StrictMono f) (i : ℤ) (s : Bool) :
    ∃ δ > 0, ∀ t ∈ Set.Ioo 0 δ,
      offset (f i) t s ∈ Set.Ioo (f (if s then i else i-1)) (f ((if s then i else i-1)+1)) := by
  cases s
  · refine ⟨f i - f (i-1), sub_pos.mpr (hf (by omega)), ?_⟩
    rintro t ⟨lo,hi⟩
    simp only [offset,Bool.false_eq_true,if_false,Set.mem_Ioo,sub_add_cancel]
    exact ⟨by linarith,by linarith⟩
  · refine ⟨f (i+1)-f i, sub_pos.mpr (hf (by omega)), ?_⟩
    rintro t ⟨lo,hi⟩
    simp only [offset,if_true,Set.mem_Ioo]
    exact ⟨by linarith,by linarith⟩

/-- On a sufficiently short open ray, the two sides determine membership,
interior and frontier independently of the distance from its origin. -/
theorem ray_local {P : Region} (reg : IsRegion P) (p : Point) (v s : Bool) :
    ∃ δ > 0, ∀ t ∈ Set.Ioo 0 δ,
      (ray p v s t ∈ P ↔ side P p v s true ∨ side P p v s false) ∧
      (ray p v s t ∈ interior P ↔ side P p v s true ∧ side P p v s false) ∧
      (ray p v s t ∈ frontier P ↔ changes P p v s) := by
  obtain ⟨f,g,W,⟨i,j⟩,hf,hg,eqP,eqp⟩ := region_grid_point reg p
  rw [← eqP, ← eqp]
  let C := mosaic f g W
  let z := node f g (i,j)
  cases v
  · let k := if s then i else i-1
    obtain ⟨δ,pos,near⟩ := offset_axis_interval hf i s
    refine ⟨δ,pos,fun t ht => ?_⟩
    have first : side C z false s true ↔ (k,j) ∈ W :=
      cell_quadrant hf hg W (i,j) s true
    have second : side C z false s false ↔ (k,j-1) ∈ W :=
      cell_quadrant hf hg W (i,j) s false
    have status := horizontal_edge_status hf hg W (k,j) (near t ht)
    change ((offset (f i) t s,g j) ∈ C ↔ (k,j) ∈ W ∨ (k,j-1) ∈ W) ∧
      ((offset (f i) t s,g j) ∈ interior C ↔ (k,j) ∈ W ∧ (k,j-1) ∈ W) ∧
      ((offset (f i) t s,g j) ∈ frontier C ↔ ¬ ((k,j) ∈ W ↔ (k,j-1) ∈ W)) at status
    change ((offset (f i) t s,g j) ∈ C ↔ side C z false s true ∨ side C z false s false) ∧
      ((offset (f i) t s,g j) ∈ interior C ↔ side C z false s true ∧ side C z false s false) ∧
      ((offset (f i) t s,g j) ∈ frontier C ↔ changes C z false s)
    simpa only [changes,first,second] using status
  · let k := if s then j else j-1
    obtain ⟨δ,pos,near⟩ := offset_axis_interval hg j s
    refine ⟨δ,pos,fun t ht => ?_⟩
    have first : side C z true s true ↔ (i,k) ∈ W :=
      cell_quadrant hf hg W (i,j) true s
    have second : side C z true s false ↔ (i-1,k) ∈ W :=
      cell_quadrant hf hg W (i,j) false s
    have status := vertical_edge_status hf hg W (i,k) (near t ht)
    change ((f i,offset (g j) t s) ∈ C ↔ (i,k) ∈ W ∨ (i-1,k) ∈ W) ∧
      ((f i,offset (g j) t s) ∈ interior C ↔ (i,k) ∈ W ∧ (i-1,k) ∈ W) ∧
      ((f i,offset (g j) t s) ∈ frontier C ↔ ¬ ((i,k) ∈ W ↔ (i-1,k) ∈ W)) at status
    change ((f i,offset (g j) t s) ∈ C ↔ side C z true s true ∨ side C z true s false) ∧
      ((f i,offset (g j) t s) ∈ interior C ↔ side C z true s true ∧ side C z true s false) ∧
      ((f i,offset (g j) t s) ∈ frontier C ↔ changes C z true s)
    simpa only [changes,first,second] using status

private theorem germ_of_local {P : Region} {p : Point} {v s : Bool} {C : Prop} {δ : ℝ}
    (dpos : 0 < δ) (near : ∀ t ∈ Set.Ioo 0 δ, ray p v s t ∈ P ↔ C) :
    germ P p v s ↔ C := by
  refine ⟨?_, fun c => ⟨δ,dpos,fun t ht => (near t ht).mpr c⟩⟩
  rintro ⟨ε,epos,visible⟩
  obtain ⟨t,tpos,td⟩ := exists_between (lt_min dpos epos)
  exact (near t ⟨tpos,td.trans_le (min_le_left _ _)⟩).mp
    (visible t ⟨tpos,td.trans_le (min_le_right _ _)⟩)

/-- A ray belongs locally to a region if either side is occupied, and
to its frontier if the two side occupancies differ. -/
theorem ray_occupancy {P : Region} (reg : IsRegion P) (p : Point) (v s : Bool) :
    (germ P p v s ↔ side P p v s true ∨ side P p v s false) ∧
    (germ (frontier P) p v s ↔ changes P p v s) := by
  obtain ⟨δ,pos,near⟩ := ray_local reg p v s
  exact ⟨germ_of_local pos (fun t ht => (near t ht).1),
    germ_of_local pos (fun t ht => (near t ht).2.2)⟩

end Lax610153Proofs
