import Lax610153.IndexTree
import Lax610153Proofs.SharedGrid
import Lax610153Proofs.MosaicContact

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking
open Lax610153.CellGrid Lax610153.SegmentTrees Lax610153.IndexTree
open scoped Classical

/-- Any finite family of regions has exact representations on one pair
of strictly increasing axes. -/
theorem finite_regions_grid (N : Finset Region) (reg : ∀ P ∈ N, IsRegion P) :
    ∃ (f g : ℤ → ℝ) (U : Region → Finset Site),
      StrictMono f ∧ StrictMono g ∧ ∀ P ∈ N, mosaic f g (U P) = P := by
  let B : Box ℝ := ⟨⟨0,1⟩,⟨0,1⟩⟩
  have properB : proper B := ⟨zero_lt_one,zero_lt_one⟩
  obtain ⟨f,g,_,_,U,hf,hg,_,_,_,eq⟩ := shared_grid N properB reg
  exact ⟨f,g,U,hf,hg,fun P hP => (eq P hP).symm⟩

private theorem region_tree_support {k : ℕ} {P : Region} {L : Set Region}
    (tree : RegionTree k P L) :
    ∃ N : Finset Region, (∀ T ∈ N, IsRegion T) ∧
      ∀ (f g : ℤ → ℝ) (U : Region → Finset Site),
        (∀ T ∈ N, mosaic f g (U T) = T) → GridTree f g U k P L := by
  induction tree with
  | leaf P reg budget =>
    refine ⟨{P}, ?_, fun f g U grid => .leaf _ reg budget (grid _ (Finset.mem_singleton_self _))⟩
    intro Q hQ
    exact (Finset.mem_singleton.mp hQ).symm ▸ reg
  | split P children V reg ne cover apart budget _ ih =>
    choose N shape grid using fun Q : ↥children => ih Q Q.2
    let union := Finset.univ.biUnion N
    have intoUnion (Q : ↥children) {T : Region} (hT : T ∈ N Q) : T ∈ union :=
      Finset.mem_biUnion.mpr ⟨Q,Finset.mem_univ _,hT⟩
    refine ⟨insert P union, ?_, ?_⟩
    · intro T hT
      rcases Finset.mem_insert.mp hT with rfl | hT
      · exact reg
      · obtain ⟨Q,_,inQ⟩ := Finset.mem_biUnion.mp hT
        exact shape Q T inQ
    · intro f g U realize
      refine .split P children V reg ne cover apart budget (realize _ (Finset.mem_insert_self _ _)) ?_
      intro Q hQ
      exact grid ⟨Q,hQ⟩ f g U (fun T hT => realize T (Finset.mem_insert_of_mem (intoUnion ⟨Q,hQ⟩ hT)))

/-- One common grid covers every node of the original region tree and
any prescribed finite family of extra regions. -/
theorem tree_grid {k : ℕ} {F : Region} {L : Set Region} (tree : RegionTree k F L)
    (extra : Finset Region) (good : ∀ P ∈ extra, IsRegion P) :
    ∃ (f g : ℤ → ℝ) (U : Region → Finset Site), StrictMono f ∧ StrictMono g ∧
      (∀ P ∈ extra, mosaic f g (U P) = P) ∧ GridTree f g U k F L := by
  obtain ⟨N, reg, realize⟩ := region_tree_support tree
  obtain ⟨f,g,U,hf,hg,grid⟩ := finite_regions_grid (N ∪ extra)
    (fun P hP => (Finset.mem_union.mp hP).elim (reg P) (good P))
  exact ⟨f,g,U,hf,hg,
    fun P hP => grid P (Finset.mem_union_right _ hP),
    realize f g U (fun P hP => grid P (Finset.mem_union_left _ hP))⟩

/-- A geometric split represented on one grid is a partition of the
parent's occupied cells. -/
theorem grid_children {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    {J : Finset Region} {P : Region} {U : Region → Finset Site}
    (grid : mosaic f g (U P) = P) (child : ∀ K ∈ J, mosaic f g (U K) = K)
    (cover : (⋃ K ∈ J, K) = P) (apart : (J : Set Region).PairwiseDisjoint interior) :
    J.biUnion U = U P ∧ (J : Set Region).PairwiseDisjoint U := by
  have union : mosaic f g (J.biUnion U) = ⋃ K ∈ J, K := by
    ext x
    constructor
    · intro hx
      obtain ⟨p,hp,inCell⟩ := Set.mem_iUnion₂.mp hx
      obtain ⟨K,hK,inK⟩ := Finset.mem_biUnion.mp hp
      exact Set.mem_iUnion₂.mpr ⟨K,hK,child K hK ▸ Set.mem_iUnion₂.mpr ⟨p,inK,inCell⟩⟩
    · intro hx
      obtain ⟨K,hK,inK⟩ := Set.mem_iUnion₂.mp hx
      rw [← child K hK] at inK
      obtain ⟨p,hp,inCell⟩ := Set.mem_iUnion₂.mp inK
      exact Set.mem_iUnion₂.mpr ⟨p, Finset.mem_biUnion.mpr ⟨K,hK,hp⟩,inCell⟩
  have same := union.trans (cover.trans grid.symm)
  refine ⟨Finset.Subset.antisymm ((mosaic_subset_iff hf hg _ _).mp same.le)
    ((mosaic_subset_iff hf hg _ _).mp same.symm.le), ?_⟩
  intro K hK T hT different
  apply Finset.disjoint_left.mpr
  intro p hp hq
  obtain ⟨x,inside⟩ := box_open_nonempty (proper_square hf hg p)
  have inRegion (R : Region) (hR : R ∈ J) (mem : p ∈ U R) : x ∈ interior R := by
    rw [← child R hR]
    exact interior_mono (fun _ h => Set.mem_iUnion₂.mpr ⟨p,mem,h⟩) inside
  exact Set.disjoint_left.mp (apart hK hT different) (inRegion K hK hp) (inRegion T hT hq)

end Lax610153Proofs
