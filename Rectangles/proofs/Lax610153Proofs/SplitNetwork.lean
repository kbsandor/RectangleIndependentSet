import Lax610153.GridNetwork
import Lax610153Proofs.GridSeparation
import Lax610153Proofs.EdgeAxes
import Lax610153Proofs.PartitionFlux
import Lax610153Proofs.GridFrontier

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.CellGrid Lax610153.Spines
open Lax610153.IndexTree Lax610153.GridIndex Lax610153.GridNetwork
open scoped Classical

/-- Each combinatorial boundary edge maps to a full frontier segment. -/
theorem edge_frontier {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    {A : Finset Site} {x y : Site} (e : edge A x y) :
    Set.uIcc (node f g x) (node f g y) ⊆ frontier (mosaic f g A) := by
  rcases e with ⟨eastward,rfl⟩ | ⟨westward,rfl⟩ | ⟨northward,rfl⟩ | ⟨southward,rfl⟩
  · exact (horizontal_frontier hf hg A x).mpr eastward
  · rw [Set.uIcc_comm]
    exact (horizontal_frontier hf hg A y).mpr westward
  · exact (vertical_frontier hf hg A x).mpr northward
  · rw [Set.uIcc_comm]
    exact (vertical_frontier hf hg A y).mpr southward

private theorem split_edge_axes {A : Finset Site} {X Y : Finset ℤ}
    (horAxis : ∀ p, hor A p → p.2 ∈ Y) (verAxis : ∀ p, ver A p → p.1 ∈ X)
    {x y : Site} (he : edge A x y) : usesAxes X Y x y := by
  rcases he with ⟨eastward,rfl⟩ | ⟨westward,rfl⟩ | ⟨northward,rfl⟩ | ⟨southward,rfl⟩
  · exact Or.inr ⟨rfl,horAxis _ eastward⟩
  · exact Or.inr ⟨rfl,horAxis y westward⟩
  · exact Or.inl ⟨rfl,verAxis _ northward⟩
  · exact Or.inl ⟨rfl,verAxis y southward⟩

/-- Clipping one split to a grid region adds only child frontier edges.
These edges use the child boundary axes and miss every retained
representative strictly inside its leaf. -/
theorem split_network {ι : Type} {S : ι → Segment} {T : Finset ι}
    {f g : ℤ → ℝ} {U : Region → Finset Site} {k : ℕ}
    {J : Finset Region} {Y : Region → Set Region}
    (hf : StrictMono f) (hg : StrictMono g) (W : Finset Site)
    (apart : (J : Set Region).PairwiseDisjoint interior)
    (below : ∀ Q ∈ J, GridTree f g U k Q (Y Q))
    (cost : (∑ Q ∈ J, sides Q) ≤ k)
    (safe : ∀ i ∈ T, ∀ x ∈ points (S i),
      ∀ K ∈ (⋃ Q ∈ J, Y Q), x ∈ K → x ∈ interior K) :
    Network f g W S T k (skeleton J (fun Q => W ∩ U Q)) := by
  have axes (Q : Region) (hQ : Q ∈ J) :
      ∃ X Y : Finset ℤ, X.card ≤ sides Q ∧ Y.card ≤ sides Q ∧
        (∀ p, hor (U Q) p → p.2 ∈ Y) ∧ ∀ p, ver (U Q) p → p.1 ∈ X := by
    obtain ⟨X,Y,xCount,yCount,horAxis,verAxis⟩ := edge_axes hf hg (U Q)
    rw [(grid_root (below Q hQ)).2.2] at xCount yCount
    exact ⟨X,Y,xCount,yCount,horAxis,verAxis⟩
  choose! Xs Ys xCount yCount horAxis verAxis using axes
  let X := J.biUnion Xs
  let Y' := J.biUnion Ys
  let Z := ⋃ Q ∈ J, frontier Q
  have countedX : X.card ≤ k := Finset.card_biUnion_le.trans ((Finset.sum_le_sum xCount).trans cost)
  have countedY : Y'.card ≤ k := Finset.card_biUnion_le.trans ((Finset.sum_le_sum yCount).trans cost)
  have sparseZ : sparse S T Z := by
    have empty : (T.filter fun i => (Z ∩ points (S i)).Nonempty) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i h
      obtain ⟨hi,x,inZ,onSegment⟩ := Finset.mem_filter.mp h
      obtain ⟨Q,hQ,onFrontier⟩ := Set.mem_iUnion₂.mp inZ
      exact grid_children_safe apart below (safe i hi x onSegment) Q hQ onFrontier
    unfold sparse
    rw [empty,Finset.card_empty]
    decide
  refine ⟨?_,?_,⟨X,Y',Z,countedX.trans (Nat.le_add_right _ _),countedY.trans (Nat.le_add_right _ _),sparseZ,?_⟩⟩
  · rintro x y ⟨Q,hQ,e⟩
    exact ⟨Q,hQ,edge_swap _ x y e⟩
  · rintro x y ⟨Q,_,e⟩
    exact ⟨W ∩ U Q,Finset.inter_subset_left,e⟩
  · rintro x y ⟨Q,hQ,e⟩ notOuter
    have childEdge := (edge_clip W (U Q) e).resolve_left notOuter
    refine ⟨split_edge_axes
      (fun p hp => Finset.mem_biUnion.mpr ⟨Q,hQ,horAxis Q hQ p hp⟩)
      (fun p hp => Finset.mem_biUnion.mpr ⟨Q,hQ,verAxis Q hQ p hp⟩) childEdge,?_⟩
    intro p hp
    have onChild := edge_frontier hf hg childEdge hp
    exact Set.mem_iUnion₂.mpr ⟨Q,hQ,(grid_root (below Q hQ)).2.2 ▸ onChild⟩

end Lax610153Proofs
