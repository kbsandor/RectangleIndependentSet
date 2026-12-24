import Lax610153.Guides
import Lax610153Proofs.GridPaths

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking
open Lax610153.CellGrid Lax610153.GridIndex Lax610153.Guides

/-- A grid frontier edge lies wholly on the geometric frontier. -/
theorem grid_edge_frontier {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (W : Finset Site) {x y : Site} (e : edge W x y) :
    Set.uIcc (node f g x) (node f g y) ⊆ frontier (mosaic f g W) := by
  rcases e with ⟨eh,rfl⟩ | ⟨eh,rfl⟩ | ⟨ev,rfl⟩ | ⟨ev,rfl⟩
  · exact (horizontal_frontier hf hg W _).mpr eh
  · rw [Set.uIcc_comm]
    exact (horizontal_frontier hf hg W _).mpr eh
  · exact (vertical_frontier hf hg W _).mpr ev
  · rw [Set.uIcc_comm]
    exact (vertical_frontier hf hg W _).mpr ev

private theorem horizontal_open_frontier {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (W : Finset Site) (x : Site) {p : Point}
    (relative : p ∈ Set.uIcc (node f g x) (node f g (east x)) \ {node f g x,node f g (east x)})
    (hit : p ∈ frontier (mosaic f g W)) : hor W x := by
  obtain ⟨u,v⟩ := p
  obtain ⟨on,ends⟩ := relative
  rw [horizontal_edge_eq hf] at on
  obtain ⟨bounds,level⟩ := on
  obtain rfl := Set.mem_singleton_iff.mp level
  have lower : f x.1 < u := lt_of_le_of_ne bounds.1 (fun eq =>
    ends (Set.mem_insert_iff.mpr (Or.inl (Prod.ext eq.symm rfl))))
  have upper : u < f (x.1+1) := lt_of_le_of_ne bounds.2 (fun eq =>
    ends (Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr (Prod.ext eq rfl)))))
  exact (horizontal_edge_status hf hg W x ⟨lower,upper⟩).2.2.mp hit

private theorem vertical_open_frontier {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (W : Finset Site) (x : Site) {p : Point}
    (relative : p ∈ Set.uIcc (node f g x) (node f g (north x)) \ {node f g x,node f g (north x)})
    (hit : p ∈ frontier (mosaic f g W)) : ver W x := by
  obtain ⟨u,v⟩ := p
  obtain ⟨on,ends⟩ := relative
  rw [vertical_edge_eq hg] at on
  obtain ⟨level,bounds⟩ := on
  obtain rfl := Set.mem_singleton_iff.mp level
  have lower : g x.2 < v := lt_of_le_of_ne bounds.1 (fun eq =>
    ends (Set.mem_insert_iff.mpr (Or.inl (Prod.ext rfl eq.symm))))
  have upper : v < g (x.2+1) := lt_of_le_of_ne bounds.2 (fun eq =>
    ends (Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr (Prod.ext rfl eq)))))
  exact (vertical_edge_status hf hg W x ⟨lower,upper⟩).2.2.mp hit

/-- A relative interior frontier point makes the cardinal edge a
frontier edge. -/
theorem open_frontier_edge {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (W : Finset Site) {x y : Site} (adj : neighbor x y) {p : Point}
    (on : p ∈ Set.uIcc (node f g x) (node f g y) \ {node f g x,node f g y})
    (hit : p ∈ frontier (mosaic f g W)) : edge W x y := by
  have opposite : p ∈ Set.uIcc (node f g y) (node f g x) \ {node f g y,node f g x} := by
    rwa [Set.uIcc_comm,Set.pair_comm]
  rcases adj with eastward | northward | westward | southward
  · subst y
    exact Or.inl ⟨horizontal_open_frontier hf hg W x on hit,rfl⟩
  · subst y
    exact Or.inr (Or.inr (Or.inl ⟨vertical_open_frontier hf hg W x on hit,rfl⟩))
  · subst x
    exact Or.inr (Or.inl ⟨horizontal_open_frontier hf hg W y opposite hit,rfl⟩)
  · subst x
    exact Or.inr (Or.inr (Or.inr ⟨vertical_open_frontier hf hg W y opposite hit,rfl⟩))

theorem open_frontier_ends {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (W : Finset Site) {x y : Site} (adj : neighbor x y) {p : Point}
    (on : p ∈ Set.uIcc (node f g x) (node f g y) \ {node f g x,node f g y})
    (hit : p ∈ frontier (mosaic f g W)) :
    node f g x ∈ frontier (mosaic f g W) ∧ node f g y ∈ frontier (mosaic f g W) := by
  have full := grid_edge_frontier hf hg W (open_frontier_edge hf hg W adj on hit)
  exact ⟨full Set.left_mem_uIcc,full Set.right_mem_uIcc⟩

/-- A cardinal edge with at least one unmarked endpoint has no marked
point in its relative interior. Both kinds of prescribed sets use the
same grid. -/
theorem mark_edge {n : ℕ} {V : Family n} {Q : Fin n → Box ℝ} {P : Region} {x y : Site}
    {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (domain : ∃ W, mosaic f g W = P)
    (boxes : ∀ i ∈ V, ∃ A, mosaic f g A = boxSet (Q i))
    (adj : neighbor x y) (out : node f g x ∉ marked P V Q ∨ node f g y ∉ marked P V Q) :
    Disjoint (Set.uIcc (node f g x) (node f g y) \ {node f g x,node f g y}) (marked P V Q) := by
  apply Set.disjoint_left.mpr
  intro p on hit
  have both : node f g x ∈ marked P V Q ∧ node f g y ∈ marked P V Q := by
    rcases hit with rim | shell
    · obtain ⟨W,rfl⟩ := domain
      obtain ⟨hx,hy⟩ := open_frontier_ends hf hg W adj on rim
      exact ⟨Or.inl hx,Or.inl hy⟩
    · obtain ⟨i,hi,inside⟩ := Set.mem_iUnion₂.mp shell
      obtain ⟨A,eq⟩ := boxes i (Finset.mem_sdiff.mp hi).1
      rw [← eq] at inside
      obtain ⟨hx,hy⟩ := open_edge_hit_ends hf hg A adj on inside
      exact ⟨Or.inr (Set.mem_iUnion₂.mpr ⟨i,hi,eq ▸ hx⟩),
        Or.inr (Set.mem_iUnion₂.mpr ⟨i,hi,eq ▸ hy⟩)⟩
  exact out.elim (fun no => no both.1) (fun no => no both.2)

private theorem occupied_incident {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (W : Finset Site) (x : Site) (hit : node f g x ∈ mosaic f g W) :
    ∃ r u : Bool, incident x r u ∈ W := by
  obtain ⟨p,hp,inCell⟩ := Set.mem_iUnion₂.mp hit
  have xl : p.1 ≤ x.1 := hf.le_iff_le.mp inCell.1.1
  have xr : x.1 ≤ p.1+1 := hf.le_iff_le.mp inCell.1.2
  have yl : p.2 ≤ x.2 := hg.le_iff_le.mp inCell.2.1
  have yr : x.2 ≤ p.2+1 := hg.le_iff_le.mp inCell.2.2
  have xs : p.1 = x.1 ∨ p.1 = x.1-1 := by omega
  have ys : p.2 = x.2 ∨ p.2 = x.2-1 := by omega
  rcases xs with sx | sx <;> rcases ys with sy | sy
  · exact ⟨true,true,(Prod.ext sx sy : p = incident x true true) ▸ hp⟩
  · exact ⟨true,false,(Prod.ext sx sy : p = incident x true false) ▸ hp⟩
  · exact ⟨false,true,(Prod.ext sx sy : p = incident x false true) ▸ hp⟩
  · exact ⟨false,false,(Prod.ext sx sy : p = incident x false false) ▸ hp⟩

/-- At a frontier grid vertex at least one cardinal frontier edge is
incident. An occupied quadrant and a vacant quadrant cannot have all
their intervening edge adjacencies equally occupied. -/
theorem node_on_frontier {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (W : Finset Site) (x : Site) :
    node f g x ∈ frontier (mosaic f g W) ↔ ∃ y, edge W x y := by
  constructor
  · intro rim
    have closed := region_isClosed (mosaic_region hf hg W)
    have hit : node f g x ∈ mosaic f g W := closed.closure_eq ▸ rim.1
    obtain ⟨r,u,occ⟩ := occupied_incident hf hg W x hit
    by_contra noEdge
    have eastAgree : (incident x true true ∈ W ↔ incident x true false ∈ W) := by
      by_contra gap
      exact noEdge ⟨east x,Or.inl ⟨by simpa [hor,incident] using gap,rfl⟩⟩
    have northAgree : (incident x true true ∈ W ↔ incident x false true ∈ W) := by
      by_contra gap
      exact noEdge ⟨north x,Or.inr (Or.inr (Or.inl ⟨by simpa [ver,incident] using gap,rfl⟩))⟩
    have done : east (incident x false true) = x := by
      simp [east,incident]
    have westAgree : (incident x false true ∈ W ↔ incident x false false ∈ W) := by
      by_contra gap
      exact noEdge ⟨incident x false true,Or.inr (Or.inl ⟨by simpa [hor,incident] using gap,done.symm⟩)⟩
    have all : ∀ a b, incident x a b ∈ W ↔ incident x true true ∈ W := by
      intro a b
      cases a <;> cases b
      · exact westAgree.symm.trans northAgree.symm
      · exact northAgree.symm
      · exact eastAgree.symm
      · exact Iff.rfl
    have tt := (all r u).mp occ
    exact rim.2 ((grid_vertex_interior hf hg W x).mpr (fun a b => (all a b).mpr tt))
  · rintro ⟨y,e⟩
    exact (grid_edge_frontier hf hg W e) Set.left_mem_uIcc

end Lax610153Proofs
