import Lax610153Proofs.MarkEdge
import Lax610153Proofs.OccupiedEdge
import Lax610153Proofs.GridPaths
import Lax610153Proofs.NetworkPath

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.Spines
open Lax610153.Shells Lax610153.CellGrid Lax610153.GridIndex Lax610153.GridNetwork
open Lax610153.Guides Lax610153.LinkChains
open scoped Classical

private theorem reverse_neighbor {x y : Site} (adj : neighbor x y) : neighbor y x := by
  rcases adj with e | e | e | e
  · exact Or.inr (Or.inr (Or.inl e))
  · exact Or.inr (Or.inr (Or.inr e))
  · exact Or.inl e
  · exact Or.inr (Or.inl e)

private theorem neighbor_align {f g : ℤ → ℝ} {x y : Site} (adj : neighbor x y) :
    aligned (node f g x) (node f g y) := by
  rcases adj with e | e | e | e
  · subst y
    exact Or.inr rfl
  · subst y
    exact Or.inl rfl
  · subst x
    exact Or.inr rfl
  · subst x
    exact Or.inl rfl

private theorem sparse_under {ι : Type} {S : ι → Segment} {T : Finset ι} {A B : Region}
    (sub : A ⊆ B) (bound : sparse S T B) : sparse S T A := by
  apply (Finset.card_le_card ?_).trans bound
  intro i hi
  obtain ⟨hT,p,hp⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hT,p,sub hp.1,hp.2⟩

/-- Extract a bounded rectilinear walk through one free network
component. The links stay in the disk, and only the two contact
endpoints meet the marked set. -/
theorem extract_walk {n : ℕ} {R : Fin n → Box ℕ} {V X : Family n} {F P : Region}
    {Q : Fin n → Box ℝ} {S : Fin n → Segment} {T : Family n} {k : ℕ}
    {f g : ℤ → ℝ} {W : Finset Site} {G : Site → Site → Prop} {p q : Site}
    (h : ShellFamily R V F Q) (reg : IsRegion P) (sub : X ⊆ V)
    (fit : ∀ i ∈ X, boxSet (Q i) ⊆ P) (hf : StrictMono f) (hg : StrictMono g)
    (domain : mosaic f g W = P) (boxes : ∀ i ∈ V, ∃ A, mosaic f g A = boxSet (Q i))
    (net : Network f g W S T k G)
    (connect : ∃ z, node f g z ∉ marked P V Q ∧
      contact G (fun x => node f g x ∈ marked P V Q) z p ∧
      contact G (fun x => node f g x ∈ marked P V Q) z q)
    (ne : p ≠ q) :
    ∃ m ≤ (k+3)^2+1, ∃ x : ℕ → Point,
      x 0 = node f g p ∧ x m = node f g q ∧
      boundedWalk S T P (marked P V Q) m x ∧
      x 0 ∈ freePart P X Q ∩ marked P V Q ∧ x m ∈ freePart P X Q ∩ marked P V Q := by
  let fixed (x : Site) := node f g x ∈ marked P V Q
  let link (x y : Site) := Set.uIcc (node f g x) (node f g y)
  let L (x y : Site) :=
    aligned (node f g x) (node f g y) ∧ link x y ⊆ P ∧
      Disjoint (link x y \ {node f g x,node f g y}) (marked P V Q) ∧
      (fixed x → node f g x ∈ freePart P X Q) ∧ (fixed y → node f g y ∈ freePart P X Q)
  have boundary (x y : Site) (e : edge W x y) : fixed x ∧ fixed y := by
    have inRim : link x y ⊆ frontier P := domain ▸ grid_edge_frontier hf hg W e
    exact ⟨Or.inl (inRim Set.left_mem_uIcc),Or.inl (inRim Set.right_mem_uIcc)⟩
  have merge (x y z : Site) (u : L x y) (v : L y z) (unmarked : ¬ fixed y)
      (line : x.1 = y.1 ∧ y.1 = z.1 ∨ x.2 = y.2 ∧ y.2 = z.2) : L x z := by
    have axes : aligned (node f g x) (node f g z) :=
      line.imp (fun e => congrArg f (e.1.trans e.2)) (fun e => congrArg g (e.1.trans e.2))
    exact ⟨axes,(join_axis hf hg line).trans (Set.union_subset u.2.1 v.2.1),
      open_join_axis hf hg line u.2.2.1 v.2.2.1 unmarked,u.2.2.2.1,v.2.2.2.2⟩
  have initial (x y : Site) (e : G x y) (clear : ¬ fixed x ∨ ¬ fixed y) : L x y := by
    obtain ⟨A,contained,incidence⟩ := net.cells x y e
    obtain ⟨adj,cell,hcell,into⟩ := occupied_edge hf hg contained incidence
    have inside : link x y ⊆ P :=
      fun _ hp => domain ▸ Set.mem_iUnion₂.mpr ⟨cell,hcell,into hp⟩
    have grid (i : Fin n) (hi : i ∈ X) := boxes i (sub hi)
    refine ⟨neighbor_align adj,inside,mark_edge hf hg ⟨W,domain⟩ boxes adj clear,?_,?_⟩
    · intro mark
      exact free_edge_end hf hg h reg fit sub grid adj (inside Set.left_mem_uIcc) mark
        (clear.resolve_left (fun bad => bad mark))
    · intro mark
      exact free_edge_end hf hg h reg fit sub grid (reverse_neighbor adj)
        (inside Set.right_mem_uIcc) mark (clear.resolve_right (fun bad => bad mark))
  obtain ⟨Z,zSparse,m,len,sites,first,last,links,middle⟩ :=
    network_path hf hg net boundary L merge initial connect ne
  let walk (i : ℕ) := node f g (sites i)
  have pos : 0 < m := by
    by_contra! notPos
    have zero : m = 0 := by omega
    exact ne (first.symm.trans (zero ▸ last))
  obtain ⟨_,_,left,right⟩ := connect
  have startMark : fixed (sites 0) := first.symm ▸ left.1
  have endMark : fixed (sites m) := last.symm ▸ right.1
  have startFree := (links 0 pos).1.2.2.2.1 startMark
  have endIndex : m-1+1 = m := by omega
  have endLink := (links (m-1) (by omega)).1.2.2.2.2
  rw [endIndex] at endLink
  refine ⟨m,len,walk,congrArg (node f g) first,congrArg (node f g) last,?_,
    ⟨startFree,startMark⟩,⟨endLink endMark,endMark⟩⟩
  refine ⟨?_,?_,middle⟩
  · intro i hi
    exact ⟨(links i hi).1.1,(links i hi).1.2.1⟩
  · intro i hi
    exact ⟨sparse_under (links i hi).2 zSparse,(links i hi).1.2.2.1⟩

end Lax610153Proofs
