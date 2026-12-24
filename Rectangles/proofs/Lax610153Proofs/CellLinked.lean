import Lax610153Proofs.CellQuadrant
import Lax610153Proofs.RegionGrid
import Lax610153Proofs.ComponentReflex
import Lax610153Proofs.SlabChain

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open scoped Classical

variable {f g : ℤ → ℝ} {P : Region}

theorem proper_square (hf : StrictMono f) (hg : StrictMono g) (p : Site) :
    proper (square f g p) :=
  ⟨hf (lt_add_one _),hg (lt_add_one _)⟩

theorem box_regular {Q : Box ℝ} (h : proper Q) : closure (interior (boxSet Q)) = boxSet Q := by
  rw [boxSet,interior_prod_eq,interior_Icc,interior_Icc,closure_prod_eq,
    closure_Ioo h.1.ne,closure_Ioo h.2.ne]

theorem box_open_nonempty {Q : Box ℝ} (h : proper Q) : (interior (boxSet Q)).Nonempty := by
  rw [boxSet,interior_prod_eq,interior_Icc,interior_Icc]
  exact (Set.nonempty_Ioo.mpr h.1).prod (Set.nonempty_Ioo.mpr h.2)

theorem finite_boxes {α : Type*} (W : Finset α) (R : α → Box ℝ)
    (reg : ∀ i ∈ W, proper (R i)) : IsRegion (⋃ i ∈ W, boxSet (R i)) := by
  let e := (Fintype.equivFin ↥W).symm
  refine ⟨_,fun j => R (e j).val,fun j => reg _ (e j).property,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion.mpr ⟨e.symm ⟨i,hi⟩,by simpa only [Equiv.apply_symm_apply] using hx⟩
  · intro hx
    obtain ⟨j,hx⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion₂.mpr ⟨_,(e j).property,hx⟩

theorem mosaic_region (hf : StrictMono f) (hg : StrictMono g) (W : Finset Site) :
    IsRegion (mosaic f g W) :=
  finite_boxes W (square f g) (fun p _ => proper_square hf hg p)

/-- Every cell incident to an interior point must be occupied. This
also applies to the two intermediate cells at a diagonal contact. -/
theorem incident_occupied (hf : StrictMono f) (hg : StrictMono g)
    {W : Finset Site} {p : Site} {x : Point} (hx : x ∈ interior (mosaic f g W))
    (hit : x ∈ boxSet (square f g p)) : p ∈ W := by
  rw [← box_regular (proper_square hf hg p)] at hit
  obtain ⟨y,hy,inCell⟩ := mem_closure_iff.mp hit _ isOpen_interior hx
  obtain ⟨q,hq,inside⟩ := Set.mem_iUnion₂.mp (interior_subset hy)
  exact (square_interior_unique hf hg inCell inside).symm ▸ hq

private theorem index_gap (hf : StrictMono f) {i j : ℤ} {x : ℝ}
    (a : x ∈ Set.Icc (f i) (f (i+1))) (b : x ∈ Set.Icc (f j) (f (j+1))) :
    i ≤ j+1 ∧ j ≤ i+1 :=
  ⟨hf.le_iff_le.mp (a.1.trans b.2),hf.le_iff_le.mp (b.1.trans a.2)⟩

private theorem contact_edge (hf : StrictMono f) (hg : StrictMono g)
    {p q : Site} {x : Point} (a : x ∈ boxSet (square f g p)) (b : x ∈ boxSet (square f g q))
    (axis : p.1 = q.1 ∨ p.2 = q.2) (diff : p ≠ q) : neighbor p q := by
  rcases p with ⟨i,j⟩
  rcases q with ⟨m,n⟩
  have xx : i ≤ m+1 ∧ m ≤ i+1 := index_gap hf a.1 b.1
  have yy : j ≤ n+1 ∧ n ≤ j+1 := index_gap hg a.2 b.2
  change i = m ∨ j = n at axis
  simp only [neighbor,east,north,Prod.ext_iff]
  have ne : ¬ (i = m ∧ j = n) := fun h => diff (Prod.ext h.1 h.2)
  omega

/-- Interior connectivity forces the occupied cells to be connected
by full sides. The proof does not join two diagonal cells at a point. -/
theorem cell_linked (hf : StrictMono f) (hg : StrictMono g) (W : Finset Site)
    (conn : IsPreconnected (interior (mosaic f g W))) : linked W := by
  intro T sub ne properT
  let U := W \ T
  have un : U.Nonempty := Finset.sdiff_nonempty.mpr (fun back => properT (Finset.Subset.antisymm sub back))
  have hits {V : Finset Site} (sv : V ⊆ W) (nv : V.Nonempty) :
      (interior (mosaic f g W) ∩ mosaic f g V).Nonempty := by
    obtain ⟨p,hp⟩ := nv
    obtain ⟨x,hx⟩ := box_open_nonempty (proper_square hf hg p)
    have one : boxSet (square f g p) ⊆ mosaic f g W := fun _ h =>
      Set.mem_iUnion₂.mpr ⟨p,sv hp,h⟩
    exact ⟨x,interior_mono one hx,Set.mem_iUnion₂.mpr ⟨p,hp,interior_subset hx⟩⟩
  have cover : interior (mosaic f g W) ⊆ mosaic f g T ∪ mosaic f g U := by
    intro x hx
    obtain ⟨p,hp,hit⟩ := Set.mem_iUnion₂.mp (interior_subset hx)
    by_cases mem : p ∈ T
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨p,mem,hit⟩)
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨p,Finset.mem_sdiff.mpr ⟨hp,mem⟩,hit⟩)
  obtain ⟨x,inside,first,second⟩ := isPreconnected_closed_iff.mp conn _ _
    (region_isClosed (mosaic_region hf hg T)) (region_isClosed (mosaic_region hf hg U))
    cover (hits sub ne) (hits Finset.sdiff_subset un)
  obtain ⟨p,hp,a⟩ := Set.mem_iUnion₂.mp first
  obtain ⟨q,hq,b⟩ := Set.mem_iUnion₂.mp second
  obtain ⟨hq,out⟩ := Finset.mem_sdiff.mp hq
  let t := (p.1,q.2)
  have c : x ∈ boxSet (square f g t) := ⟨a.1,b.2⟩
  by_cases h : t ∈ T
  · exact ⟨t,h,q,hq,out,contact_edge hf hg c b (Or.inr rfl) (fun eq => out (eq ▸ h))⟩
  exact ⟨p,hp,t,incident_occupied hf hg inside c,h,
    contact_edge hf hg a c (Or.inl rfl) (fun eq => h (eq ▸ hp))⟩

end Lax610153Proofs
