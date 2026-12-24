import Lax610153.Guides
import Lax610153Proofs.GridFrontier

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking
open Lax610153.CellGrid Lax610153.GridIndex Lax610153.Shells Lax610153.Guides
open scoped Classical

private theorem horizontal_in_cell {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (p : Site) (up : Bool) :
    Set.uIcc (node f g p) (node f g (east p)) ⊆ boxSet (square f g (incident p true up)) := by
  rw [horizontal_edge_eq hf]
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  obtain rfl := Set.mem_singleton_iff.mp hy
  refine ⟨hx, hg.monotone ?_, hg.monotone ?_⟩
  · change (if up then p.2 else p.2-1) ≤ p.2
    split <;> omega
  · change p.2 ≤ (if up then p.2 else p.2-1)+1
    split <;> omega

private theorem vertical_in_cell {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (p : Site) (right : Bool) :
    Set.uIcc (node f g p) (node f g (north p)) ⊆ boxSet (square f g (incident p right true)) := by
  rw [vertical_edge_eq hg]
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  obtain rfl := Set.mem_singleton_iff.mp hx
  refine ⟨⟨hf.monotone ?_, hf.monotone ?_⟩, hy⟩
  · change (if right then p.1 else p.1-1) ≤ p.1
    split <;> omega
  · change p.1 ≤ (if right then p.1 else p.1-1)+1
    split <;> omega

private theorem different_membership {a b : Prop} (diff : ¬ (a ↔ b)) : a ∨ b := by
  by_contra! both
  exact diff (iff_of_false both.1 both.2)

/-- A boundary edge of an occupied submosaic belongs to at least one
closed cell of the ambient mosaic. -/
theorem occupied_edge {A W : Finset Site} {x y : Site} {f g : ℤ → ℝ}
    (hf : StrictMono f) (hg : StrictMono g) (sub : A ⊆ W) (e : edge A x y) :
    neighbor x y ∧ ∃ p ∈ W, Set.uIcc (node f g x) (node f g y) ⊆ boxSet (square f g p) := by
  have horizontal (p : Site) (h : hor A p) :
      ∃ q ∈ W, Set.uIcc (node f g p) (node f g (east p)) ⊆ boxSet (square f g q) := by
    rcases different_membership h with up | down
    · exact ⟨p,sub up,horizontal_in_cell hf hg p true⟩
    · exact ⟨(p.1,p.2-1),sub down,horizontal_in_cell hf hg p false⟩
  have vertical (p : Site) (h : ver A p) :
      ∃ q ∈ W, Set.uIcc (node f g p) (node f g (north p)) ⊆ boxSet (square f g q) := by
    rcases different_membership h with right | left
    · exact ⟨p,sub right,vertical_in_cell hf hg p true⟩
    · exact ⟨(p.1-1,p.2),sub left,vertical_in_cell hf hg p false⟩
  rcases e with ⟨p,rfl⟩ | ⟨p,rfl⟩ | ⟨p,rfl⟩ | ⟨p,rfl⟩
  · exact ⟨Or.inl rfl,horizontal x p⟩
  · exact ⟨Or.inr (Or.inr (Or.inl rfl)),by simpa only [Set.uIcc_comm] using horizontal y p⟩
  · exact ⟨Or.inr (Or.inl rfl),vertical x p⟩
  · exact ⟨Or.inr (Or.inr (Or.inr rfl)),by simpa only [Set.uIcc_comm] using vertical y p⟩

private theorem interior_neighbor_mem {A : Finset Site} {x y : Site} {f g : ℤ → ℝ}
    (hf : StrictMono f) (hg : StrictMono g) (adj : neighbor x y)
    (inner : node f g x ∈ interior (mosaic f g A)) :
    node f g y ∈ mosaic f g A := by
  have cells := (grid_vertex_interior hf hg A x).mp inner
  rcases adj with eastward | northward | westward | southward
  · subst y
    exact Set.mem_iUnion₂.mpr ⟨x,cells true true,horizontal_in_cell hf hg x true Set.right_mem_uIcc⟩
  · subst y
    exact Set.mem_iUnion₂.mpr ⟨x,cells true true,vertical_in_cell hf hg x true Set.right_mem_uIcc⟩
  · subst x
    have cell : y ∈ A := by
      have eq : incident (east y) false true = y := by rw [incident,east]; simp
      exact eq ▸ cells false true
    exact Set.mem_iUnion₂.mpr ⟨y,cell,horizontal_in_cell hf hg y true Set.left_mem_uIcc⟩
  · subst x
    have cell : y ∈ A := by
      have eq : incident (north y) true false = y := by rw [incident,north]; simp
      exact eq ▸ cells true false
    exact Set.mem_iUnion₂.mpr ⟨y,cell,vertical_in_cell hf hg y true Set.left_mem_uIcc⟩

/-- A marked endpoint beside an unmarked grid vertex cannot be in the
interior of a prescribed shell. -/
theorem free_edge_end {n : ℕ} {R : Fin n → Box ℕ} {V X : Family n}
    {F P : Region} {Q : Fin n → Box ℝ} {x y : Site} {f g : ℤ → ℝ}
    (hf : StrictMono f) (hg : StrictMono g) (h : ShellFamily R V F Q) (_reg : IsRegion P)
    (fit : ∀ i ∈ X, boxSet (Q i) ⊆ P) (sub : X ⊆ V)
    (grid : ∀ i ∈ X, ∃ A, mosaic f g A = boxSet (Q i))
    (adj : neighbor x y) (inside : node f g x ∈ P)
    (mark : node f g x ∈ marked P V Q) (out : node f g y ∉ marked P V Q) :
    node f g x ∈ freePart P X Q := by
  refine ⟨inside,?_⟩
  intro occupied
  obtain ⟨i,hi,inner⟩ := Set.mem_iUnion₂.mp occupied
  have notRim : node f g x ∉ frontier P :=
    fun rim => rim.2 (interior_mono (fit i hi) inner)
  obtain ⟨j,hj,onJ⟩ := Set.mem_iUnion₂.mp (mark.resolve_left notRim)
  have jV := (Finset.mem_sdiff.mp hj).1
  have same : i = j := by
    by_contra diff
    exact Set.disjoint_left.mp (h.separate (sub hi) jV diff) (interior_subset inner) onJ
  subst j
  obtain ⟨A,eq⟩ := grid i hi
  rw [← eq] at inner
  have endIn := interior_neighbor_mem hf hg adj inner
  rw [eq] at endIn
  exact out (Or.inr (Set.mem_iUnion₂.mpr ⟨i,hj,endIn⟩))

end Lax610153Proofs
