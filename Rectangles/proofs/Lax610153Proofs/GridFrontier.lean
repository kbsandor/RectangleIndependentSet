import Lax610153Proofs.CellLinked
import Mathlib.Order.Interval.Set.UnorderedInterval

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.CellGrid
open scoped Classical

private theorem axis_cell_index {f : ℤ → ℝ} (hf : StrictMono f) {i j : ℤ} {x : ℝ}
    (inside : x ∈ Set.Ioo (f i) (f (i+1))) (closed : x ∈ Set.Icc (f j) (f (j+1))) : i = j := by
  rcases lt_trichotomy i j with before | same | after
  · exact (not_lt_of_ge ((hf.monotone (show i+1 ≤ j by omega)).trans closed.1) inside.2).elim
  · exact same
  · exact (not_lt_of_ge (closed.2.trans (hf.monotone (show j+1 ≤ i by omega))) inside.1).elim

/-- Away from the endpoints of a horizontal unit edge, just the two
incident cells determine membership, interior, and frontier. -/
theorem horizontal_edge_status {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (W : Finset Site) (p : Site) {x : ℝ} (hx : x ∈ Set.Ioo (f p.1) (f (p.1+1))) :
    ((x,g p.2) ∈ mosaic f g W ↔ p ∈ W ∨ (p.1,p.2-1) ∈ W) ∧
    ((x,g p.2) ∈ interior (mosaic f g W) ↔ p ∈ W ∧ (p.1,p.2-1) ∈ W) ∧
    ((x,g p.2) ∈ frontier (mosaic f g W) ↔ ¬ (p ∈ W ↔ (p.1,p.2-1) ∈ W)) := by
  let below : Site := (p.1,p.2-1)
  have higher : g p.2 < g (p.2+1) := hg (by omega)
  have lower : g (p.2-1) < g p.2 := hg (by omega)
  have upBox : (x,g p.2) ∈ boxSet (square f g p) := ⟨⟨hx.1.le,hx.2.le⟩,le_rfl,higher.le⟩
  have downBox : (x,g p.2) ∈ boxSet (square f g below) := by
    refine ⟨⟨hx.1.le,hx.2.le⟩,lower.le,?_⟩
    change g p.2 ≤ g (p.2-1+1)
    rw [sub_add_cancel]
  have mem : (x,g p.2) ∈ mosaic f g W ↔ p ∈ W ∨ below ∈ W := by
    constructor
    · intro hit
      obtain ⟨q,hq,inBox⟩ := Set.mem_iUnion₂.mp hit
      have eqX : p.1 = q.1 := axis_cell_index hf hx inBox.1
      have first : q.2 ≤ p.2 := hg.le_iff_le.mp inBox.2.1
      have last : p.2 ≤ q.2+1 := hg.le_iff_le.mp inBox.2.2
      by_cases same : q.2 = p.2
      · exact Or.inl (Prod.ext eqX.symm same ▸ hq)
      · have eqY : q.2 = p.2-1 := by omega
        have eq : q = below := Prod.ext eqX.symm eqY
        exact Or.inr (eq ▸ hq)
    · rintro (hin | hin)
      · exact Set.mem_iUnion₂.mpr ⟨p,hin,upBox⟩
      · exact Set.mem_iUnion₂.mpr ⟨below,hin,downBox⟩
  have inside : (x,g p.2) ∈ interior (mosaic f g W) ↔ p ∈ W ∧ below ∈ W := by
    constructor
    · intro atPoint
      exact ⟨incident_occupied hf hg atPoint upBox,incident_occupied hf hg atPoint downBox⟩
    · rintro ⟨up,down⟩
      let N := Set.Ioo (f p.1) (f (p.1+1)) ×ˢ Set.Ioo (g (p.2-1)) (g (p.2+1))
      have sub : N ⊆ mosaic f g W := by
        rintro ⟨a,b⟩ ⟨xNear,yNear⟩
        by_cases low : b ≤ g p.2
        · refine Set.mem_iUnion₂.mpr ⟨below,down,⟨xNear.1.le,xNear.2.le⟩,yNear.1.le,?_⟩
          change b ≤ g (p.2-1+1)
          rwa [sub_add_cancel]
        · exact Set.mem_iUnion₂.mpr ⟨p,up,⟨xNear.1.le,xNear.2.le⟩,(le_of_not_ge low),yNear.2.le⟩
      exact (interior_maximal sub (isOpen_Ioo.prod isOpen_Ioo)) ⟨hx,lower,higher⟩
  refine ⟨mem,inside,?_⟩
  change (x,g p.2) ∈ frontier (mosaic f g W) ↔ ¬ (p ∈ W ↔ below ∈ W)
  rw [frontier, (region_isClosed (mosaic_region hf hg W)).closure_eq, Set.mem_sdiff, mem, inside]
  tauto

private def swappedCells (W : Finset Site) : Finset Site := W.image Prod.swap

private theorem swapped_mem (W : Finset Site) (p : Site) : p.swap ∈ swappedCells W ↔ p ∈ W := by
  constructor
  · intro hp
    obtain ⟨q,hq,eq⟩ := Finset.mem_image.mp hp
    have same : q = p := by simpa only [Prod.swap_swap] using congrArg Prod.swap eq
    exact same ▸ hq
  · exact fun hp => Finset.mem_image_of_mem _ hp

private theorem swap_mosaic (f g : ℤ → ℝ) (W : Finset Site) :
    Homeomorph.prodComm ℝ ℝ '' mosaic f g W = mosaic g f (swappedCells W) := by
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨p,hp,inCell⟩ := Set.mem_iUnion₂.mp hy
    exact Set.mem_iUnion₂.mpr ⟨p.swap,(swapped_mem W p).mpr hp,inCell.2,inCell.1⟩
  · intro hz
    obtain ⟨q,hq,inCell⟩ := Set.mem_iUnion₂.mp hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    exact ⟨z.swap,Set.mem_iUnion₂.mpr ⟨p,hp,inCell.2,inCell.1⟩,rfl⟩

private theorem image_at {e : Point ≃ₜ Point} {P : Region} {x : Point} :
    e x ∈ e '' P ↔ x ∈ P := by
  constructor
  · rintro ⟨y,hy,eq⟩
    exact e.injective eq ▸ hy
  · exact fun hy => ⟨x,hy,rfl⟩

/-- Away from the endpoints of a vertical unit edge, just the two
incident cells determine membership, interior, and frontier. -/
theorem vertical_edge_status {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (W : Finset Site) (p : Site) {y : ℝ} (hy : y ∈ Set.Ioo (g p.2) (g (p.2+1))) :
    ((f p.1,y) ∈ mosaic f g W ↔ p ∈ W ∨ (p.1-1,p.2) ∈ W) ∧
    ((f p.1,y) ∈ interior (mosaic f g W) ↔ p ∈ W ∧ (p.1-1,p.2) ∈ W) ∧
    ((f p.1,y) ∈ frontier (mosaic f g W) ↔ ¬ (p ∈ W ↔ (p.1-1,p.2) ∈ W)) := by
  let e := Homeomorph.prodComm ℝ ℝ
  let z : Point := (f p.1,y)
  have moved : e '' mosaic f g W = mosaic g f (swappedCells W) := swap_mosaic f g W
  have mem : (y,f p.1) ∈ mosaic g f (swappedCells W) ↔ z ∈ mosaic f g W := by
    rw [← moved]
    exact image_at (e := e) (x := z)
  have inside : (y,f p.1) ∈ interior (mosaic g f (swappedCells W)) ↔ z ∈ interior (mosaic f g W) := by
    rw [← moved, ← e.image_interior]
    exact image_at (e := e) (x := z)
  have rim : (y,f p.1) ∈ frontier (mosaic g f (swappedCells W)) ↔ z ∈ frontier (mosaic f g W) := by
    rw [← moved, ← e.image_frontier]
    exact image_at (e := e) (x := z)
  have status := horizontal_edge_status hg hf (swappedCells W) p.swap hy
  change ((y,f p.1) ∈ mosaic g f (swappedCells W) ↔ p.swap ∈ swappedCells W ∨
    ((p.1-1,p.2) : Site).swap ∈ swappedCells W) ∧
    ((y,f p.1) ∈ interior (mosaic g f (swappedCells W)) ↔ p.swap ∈ swappedCells W ∧
    ((p.1-1,p.2) : Site).swap ∈ swappedCells W) ∧
    ((y,f p.1) ∈ frontier (mosaic g f (swappedCells W)) ↔ ¬ (p.swap ∈ swappedCells W ↔
    ((p.1-1,p.2) : Site).swap ∈ swappedCells W)) at status
  simpa only [mem,inside,rim,swapped_mem,z] using status

theorem horizontal_edge_eq {f g : ℤ → ℝ} (hf : StrictMono f) (p : Site) :
    Set.uIcc (node f g p) (node f g (east p)) =
      Set.Icc (f p.1) (f (p.1+1)) ×ˢ {g p.2} := by
  rw [Set.uIcc_prod_eq]
  change Set.uIcc (f p.1) (f (p.1+1)) ×ˢ Set.uIcc (g p.2) (g p.2) = _
  rw [Set.uIcc_of_le (hf.monotone (by omega)), Set.uIcc_self]

theorem vertical_edge_eq {f g : ℤ → ℝ} (hg : StrictMono g) (p : Site) :
    Set.uIcc (node f g p) (node f g (north p)) =
      {f p.1} ×ˢ Set.Icc (g p.2) (g (p.2+1)) := by
  rw [Set.uIcc_prod_eq]
  change Set.uIcc (f p.1) (f p.1) ×ˢ Set.uIcc (g p.2) (g (p.2+1)) = _
  rw [Set.uIcc_of_le (hg.monotone (by omega)), Set.uIcc_self]

/-- The complete horizontal unit edge, including its endpoints, is on
the frontier exactly when its incident cell occupancies differ. -/
theorem horizontal_frontier {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (W : Finset Site) (p : Site) :
    Set.uIcc (node f g p) (node f g (east p)) ⊆ frontier (mosaic f g W) ↔
      ¬ (p ∈ W ↔ (p.1,p.2-1) ∈ W) := by
  rw [horizontal_edge_eq hf]
  have length : f p.1 < f (p.1+1) := hf (by omega)
  constructor
  · intro sub
    obtain ⟨x,lo,hi⟩ := exists_between length
    exact (horizontal_edge_status hf hg W p ⟨lo,hi⟩).2.2.mp (sub ⟨⟨lo.le,hi.le⟩,rfl⟩)
  · intro mixed
    have closedEdge : closure (Set.Ioo (f p.1) (f (p.1+1)) ×ˢ {g p.2}) =
        Set.Icc (f p.1) (f (p.1+1)) ×ˢ {g p.2} := by
      rw [closure_prod_eq, closure_Ioo length.ne, isClosed_singleton.closure_eq]
    rw [← closedEdge]
    apply closure_minimal _ isClosed_frontier
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact (horizontal_edge_status hf hg W p hx).2.2.mpr mixed

/-- The complete vertical unit edge, including its endpoints, is on
the frontier exactly when its incident cell occupancies differ. -/
theorem vertical_frontier {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (W : Finset Site) (p : Site) :
    Set.uIcc (node f g p) (node f g (north p)) ⊆ frontier (mosaic f g W) ↔
      ¬ (p ∈ W ↔ (p.1-1,p.2) ∈ W) := by
  rw [vertical_edge_eq hg]
  have length : g p.2 < g (p.2+1) := hg (by omega)
  constructor
  · intro sub
    obtain ⟨y,lo,hi⟩ := exists_between length
    exact (vertical_edge_status hf hg W p ⟨lo,hi⟩).2.2.mp (sub ⟨rfl,lo.le,hi.le⟩)
  · intro mixed
    have closedEdge : closure ({f p.1} ×ˢ Set.Ioo (g p.2) (g (p.2+1))) =
        {f p.1} ×ˢ Set.Icc (g p.2) (g (p.2+1)) := by
      rw [closure_prod_eq, isClosed_singleton.closure_eq, closure_Ioo length.ne]
    rw [← closedEdge]
    apply closure_minimal _ isClosed_frontier
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact (vertical_edge_status hf hg W p hy).2.2.mpr mixed

theorem grid_vertex_interior {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (W : Finset Site) (p : Site) :
    node f g p ∈ interior (mosaic f g W) ↔ ∀ r u, incident p r u ∈ W :=
  (interior_quadrants (region_isClosed (mosaic_region hf hg W))).trans
    (forall_congr' fun r => forall_congr' fun u => cell_quadrant hf hg W p r u)

theorem horizontal_interior {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (W : Finset Site) (p : Site) :
    Set.uIcc (node f g p) (node f g (east p)) ⊆ interior (mosaic f g W) ↔
      (∀ r u, incident p r u ∈ W) ∧ (∀ r u, incident (east p) r u ∈ W) := by
  constructor
  · exact fun sub => ⟨(grid_vertex_interior hf hg W p).mp (sub Set.left_mem_uIcc),
      (grid_vertex_interior hf hg W (east p)).mp (sub Set.right_mem_uIcc)⟩
  · rintro ⟨atStart,atEnd⟩
    rw [horizontal_edge_eq hf]
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    obtain rfl := Set.mem_singleton_iff.mp hy
    change x ∈ Set.Icc (f p.1) (f (p.1+1)) at hx
    rcases hx.1.lt_or_eq with lo | lo
    · rcases hx.2.lt_or_eq with hi | hi
      · exact (horizontal_edge_status hf hg W p ⟨lo,hi⟩).2.1.mpr ⟨atStart true true,atStart true false⟩
      · subst x
        exact (grid_vertex_interior hf hg W (east p)).mpr atEnd
    · subst x
      exact (grid_vertex_interior hf hg W p).mpr atStart

theorem vertical_interior {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (W : Finset Site) (p : Site) :
    Set.uIcc (node f g p) (node f g (north p)) ⊆ interior (mosaic f g W) ↔
      (∀ r u, incident p r u ∈ W) ∧ (∀ r u, incident (north p) r u ∈ W) := by
  constructor
  · exact fun sub => ⟨(grid_vertex_interior hf hg W p).mp (sub Set.left_mem_uIcc),
      (grid_vertex_interior hf hg W (north p)).mp (sub Set.right_mem_uIcc)⟩
  · rintro ⟨atStart,atEnd⟩
    rw [vertical_edge_eq hg]
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    obtain rfl := Set.mem_singleton_iff.mp hx
    change y ∈ Set.Icc (g p.2) (g (p.2+1)) at hy
    rcases hy.1.lt_or_eq with lo | lo
    · rcases hy.2.lt_or_eq with hi | hi
      · exact (vertical_edge_status hf hg W p ⟨lo,hi⟩).2.1.mpr ⟨atStart true true,atStart false true⟩
      · subst y
        exact (grid_vertex_interior hf hg W (north p)).mpr atEnd
    · subst y
      exact (grid_vertex_interior hf hg W p).mpr atStart

end Lax610153Proofs
