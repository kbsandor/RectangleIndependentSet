import Lax610153.IndexTree
import Lax610153Proofs.TreeGraft
import Lax610153Proofs.SlabChain

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.CellGrid
open Lax610153.IndexTree Lax610153.SegmentTrees
open scoped Classical

theorem grid_root {f g : ℤ → ℝ} {U : Region → Finset Site} {k : ℕ} {P : Region}
    {L : Set Region} (t : GridTree f g U k P L) :
    IsRegion P ∧ sides P ≤ k ∧ mosaic f g (U P) = P := by
  cases t with
  | leaf P reg budget grid => exact ⟨reg,budget,grid⟩
  | split P J V reg _ _ _ budget grid _ =>
    exact ⟨reg,(Nat.le_add_right _ _).trans budget,grid⟩

theorem grid_forget {f g : ℤ → ℝ} {U : Region → Finset Site} {k : ℕ} {P : Region}
    {L : Set Region} (t : GridTree f g U k P L) : RegionTree k P L := by
  induction t with
  | leaf P reg budget _ => exact RegionTree.leaf P reg budget
  | split P J V reg ne cover apart budget _ _ ih =>
    exact RegionTree.split P J V reg ne cover apart budget ih

/-- If a point lies in the root and belongs only to leaf interiors, it
belongs to the interior of the root. -/
theorem grid_stop {f g : ℤ → ℝ} {U : Region → Finset Site} {k : ℕ} {P : Region}
    {L : Set Region} (t : GridTree f g U k P L) {x : Point} (hx : x ∈ P)
    (safe : ∀ K ∈ L, x ∈ K → x ∈ interior K) : x ∈ interior P := by
  have t' := grid_forget t
  have cover := (tree_leaf_partition t').1
  rw [← cover] at hx
  obtain ⟨K, hK, inLeaf⟩ := Set.mem_iUnion₂.mp hx
  exact interior_mono (tree_leaf_subset t' hK) (safe K hK inLeaf)

/-- A point belonging only to the interiors of descendant leaves lies
on no child frontier. -/
theorem grid_children_safe {f g : ℤ → ℝ} {U : Region → Finset Site} {k : ℕ}
    {J : Finset Region} {Y : Region → Set Region}
    (_apart : (J : Set Region).PairwiseDisjoint interior)
    (below : ∀ Q ∈ J, GridTree f g U k Q (Y Q)) {x : Point}
    (hx : ∀ K ∈ (⋃ Q ∈ J, Y Q), x ∈ K → x ∈ interior K) :
    ∀ Q ∈ J, x ∉ frontier Q := by
  intro Q hQ boundary
  have closed := region_isClosed (grid_root (below Q hQ)).1
  have mem : x ∈ Q := closed.closure_eq ▸ boundary.1
  exact boundary.2 (grid_stop (below Q hQ) mem (fun K hK =>
    hx K (Set.mem_iUnion₂.mpr ⟨Q,hQ,hK⟩)))

private theorem leaf_region {k : ℕ} {P K : Region} {L : Set Region}
    (tree : RegionTree k P L) (leaf : K ∈ L) : IsRegion K := by
  induction tree with
  | leaf P reg budget =>
    exact (Set.mem_singleton_iff.mp leaf).symm ▸ reg
  | split P J V reg ne cover apart budget _ ih =>
    obtain ⟨Q,hQ,inQ⟩ := Set.mem_iUnion₂.mp leaf
    exact ih Q hQ inQ

/-- A point inside one leaf lies in the interior of any leaf containing
it. In particular this holds for every point of a retained representative. -/
theorem isolated_point_safe {k : ℕ} {P K : Region} {L : Set Region}
    (tree : RegionTree k P L) (leaf : K ∈ L) {x : Point} (inside : x ∈ interior K) :
    ∀ Q ∈ L, x ∈ Q → x ∈ interior Q := by
  intro Q hQ atQ
  by_cases same : Q = K
  · exact same.symm ▸ inside
  · have apart := (tree_leaf_partition tree).2 hQ leaf same
    have avoid := apart.closure_left isOpen_interior
    rw [region_closure_interior (leaf_region tree hQ)] at avoid
    exact (Set.disjoint_left.mp avoid atQ inside).elim

end Lax610153Proofs
