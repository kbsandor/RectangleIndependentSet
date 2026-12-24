import Lax610153Proofs.NetCells
import Lax610153Proofs.GridFrontier

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.CellGrid Lax610153.GridIndex Lax610153.PlaneNet
open scoped Classical

private theorem difference_requires_rim {T W : Finset Site} {x y : Site}
    (diff : ¬ (x ∈ T \ W ↔ y ∈ T \ W))
    (locate : (¬ (x ∈ T ↔ y ∈ T)) → x ∈ W ∨ y ∈ W) :
    ¬ (x ∈ W ↔ y ∈ W) := by
  intro equal
  apply diff
  simp only [Finset.mem_sdiff]
  by_cases left : x ∈ W
  · simp [left,equal.mp left]
  · have right : y ∉ W := fun h => left (equal.mpr h)
    have same : x ∈ T ↔ y ∈ T := by
      by_contra apart
      exact (locate apart).elim left right
    simpa only [left,right,not_false_eq_true,and_true] using same

/-- If the boundary of a mosaic lies in another mosaic, the boundary
of the cells outside it consists of edges of the second mosaic. -/
theorem outer_edges {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    {T W : Finset Site} (inside : lines f g (edge T) ⊆ mosaic f g W) :
    ∀ p q, edge (T \ W) p q → edge W p q := by
  have horizontal (p : Site) (e : hor (T \ W) p) : edge W p (east p) := by
    apply (rim_east W p).mpr
    apply difference_requires_rim e
    intro diff
    have eT := (rim_east T p).mpr diff
    obtain ⟨x,hx,hy⟩ := exists_between (hf (show p.1 < p.1+1 by omega))
    have on : (x,g p.2) ∈ Set.uIcc (node f g p) (node f g (east p)) := by
      rw [horizontal_edge_eq hf]
      exact ⟨⟨hx.le,hy.le⟩,rfl⟩
    exact (horizontal_edge_status hf hg W p ⟨hx,hy⟩).1.mp (inside ⟨p,east p,eT,on⟩)
  have vertical (p : Site) (e : ver (T \ W) p) : edge W p (north p) := by
    apply (rim_north W p).mpr
    apply difference_requires_rim e
    intro diff
    have eT := (rim_north T p).mpr diff
    obtain ⟨y,hx,hy⟩ := exists_between (hg (show p.2 < p.2+1 by omega))
    have on : (f p.1,y) ∈ Set.uIcc (node f g p) (node f g (north p)) := by
      rw [vertical_edge_eq hg]
      exact ⟨rfl,hx.le,hy.le⟩
    exact (vertical_edge_status hf hg W p ⟨hx,hy⟩).1.mp (inside ⟨p,north p,eT,on⟩)
  intro p q e
  rcases e with ⟨h,rfl⟩ | ⟨h,rfl⟩ | ⟨h,rfl⟩ | ⟨h,rfl⟩
  · exact horizontal p h
  · exact grid_edge_symm (horizontal q h)
  · exact vertical p h
  · exact grid_edge_symm (vertical q h)

private theorem shared_occupancy {T W C : Finset Site} {a : Prop}
    (tw : T ⊆ W) (cw : C ⊆ W) (const : ∀ x ∈ C, x ∈ T ↔ a) {x y : Site}
    (c : ¬ (x ∈ C ↔ y ∈ C)) (w : ¬ (x ∈ W ↔ y ∈ W)) :
    ¬ (x ∈ T ↔ y ∈ T) ↔ a := by
  by_cases inX : x ∈ C
  · have vacant : y ∉ W := fun hy => w (iff_of_true (cw inX) hy)
    have absent : y ∉ T := fun hy => vacant (tw hy)
    simpa [absent] using const x inX
  · have inY : y ∈ C := by
      by_contra absent
      exact c (iff_of_false inX absent)
    have vacant : x ∉ W := fun hx => w (iff_of_true hx (cw inY))
    have absent : x ∉ T := fun hx => vacant (tw hx)
    simpa [absent] using const y inY

/-- On a shared rim edge, the occupied incident cell determines
whether the edge belongs to the boundary of the selected cells. -/
theorem rim_shared {T W C : Finset Site} {a : Prop}
    (tw : T ⊆ W) (cw : C ⊆ W) (const : ∀ x ∈ C, x ∈ T ↔ a)
    {p q : Site} (c : edge C p q) (w : edge W p q) : edge T p q ↔ a := by
  have horizontal (p : Site) (c : hor C p) (w : edge W p (east p)) : edge T p (east p) ↔ a :=
    (rim_east T p).trans (shared_occupancy tw cw const c ((rim_east W p).mp w))
  have vertical (p : Site) (c : ver C p) (w : edge W p (north p)) : edge T p (north p) ↔ a :=
    (rim_north T p).trans (shared_occupancy tw cw const c ((rim_north W p).mp w))
  have symm {x y : Site} : edge T x y ↔ edge T y x := ⟨grid_edge_symm,grid_edge_symm⟩
  rcases c with ⟨e,rfl⟩ | ⟨e,rfl⟩ | ⟨e,rfl⟩ | ⟨e,rfl⟩
  · exact horizontal p e w
  · exact symm.trans (horizontal q e (grid_edge_symm w))
  · exact vertical p e w
  · exact symm.trans (vertical q e (grid_edge_symm w))

end Lax610153Proofs
