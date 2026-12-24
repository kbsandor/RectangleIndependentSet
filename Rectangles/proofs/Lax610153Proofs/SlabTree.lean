import Lax610153.SegmentTrees
import Lax610153Proofs.SlabSegments

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.SegmentTrees
open scoped Classical

private theorem empty_slab_leaves {U V : Finset Region} {P : Region}
    (tree : SlabPeeling U P V) (empty : P = ∅) : V = {∅} := by
  induction tree with
  | leaf P _ => rw [empty]
  | @split P R V _ _ _ sub _ ih =>
    have hR : R = ∅ := Set.subset_empty_iff.mp (empty ▸ sub)
    rw [ih hR, empty, hR]
    simp

/-- A bounded peeling partition is a region tree with the same leaves. When
the two children coincide, both are empty and the recursive tree already
has the required leaf set. -/
theorem slab_tree {U V : Finset Region} {P : Region} {k : ℕ} {tree : SlabPeeling U P V}
    (width : SlabPeeling.Bounded U k tree) : RegionTree (192*k^2) P (V : Set Region) := by
  induction width with
  | @leaf P host price =>
    rw [Finset.coe_singleton]
    exact RegionTree.leaf P host (price.trans (Nat.mul_le_mul_right _ (by decide)))
  | @split P R V _ host part sub next price leafPrice _ ih =>
    let D := closure (P \ R)
    have cover : D ∪ R = P := slab_union (region_isClosed host) sub
    by_cases same : D = R
    · have hP : P = R := by simpa only [same, Set.union_self] using cover.symm
      have hR : R = ∅ := by simpa [D, hP] using same.symm
      have eqV := empty_slab_leaves next hR
      have collapse : insert D V = V := by simp [same, hR, eqV]
      change RegionTree _ P (↑(insert D V) : Set Region)
      rw [collapse, hP]
      exact ih
    let children : Finset Region := insert D {R}
    let leaves (Q : Region) : Set Region := if Q = D then {D} else (V : Set Region)
    have leafUnion : (⋃ Q ∈ children, leaves Q) = (↑(insert D V) : Set Region) := by
      rw [show children = insert D {R} from rfl, Finset.set_biUnion_insert]
      simp [leaves, Ne.symm same, Set.singleton_union]
    change RegionTree _ P (↑(insert D V) : Set Region)
    rw [← leafUnion]
    refine RegionTree.split P children leaves host (Finset.insert_nonempty _ _) ?_ ?_ ?_ ?_
    · simpa [children, Finset.set_biUnion_insert] using cover
    · rw [show children = insert D {R} from rfl, Finset.coe_insert, Finset.coe_singleton]
      apply (Set.pairwiseDisjoint_singleton R interior).insert
      intro Q hQ _
      rw [Set.mem_singleton_iff.mp hQ]
      exact (slab_interior_avoids part).mono_right interior_subset
    · have notMem : D ∉ ({R} : Finset Region) :=
        fun mem => same (Finset.mem_singleton.mp mem)
      change sides P + (∑ Q ∈ insert D {R}, sides Q) ≤ 192*k^2
      rw [Finset.sum_insert notMem, Finset.sum_singleton]
      simpa only [Nat.add_assoc, Nat.add_comm (sides D) (sides R)] using price
    · intro Q hQ
      rcases Finset.mem_insert.mp hQ with eq | hQ
      · subst Q
        simpa only [leaves, if_pos rfl] using
          RegionTree.leaf (W := 192*k^2) D (region_slab host part)
            (leafPrice.trans (Nat.mul_le_mul_right _ (by decide)))
      · have eq := Finset.mem_singleton.mp hQ
        subst Q
        simpa only [leaves, if_neg (Ne.symm same)] using ih

end Lax610153Proofs
