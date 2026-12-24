import Lax610153Proofs.IndexPartition
import Lax610153Proofs.TreeGrid
import Lax610153Proofs.SplitNetwork
import Lax610153Proofs.LeafNetwork
import Lax610153Proofs.BisectCells

namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open scoped Classical

open Lax610153.GridIndex Lax610153.IndexTree Lax610153.GridNetwork
open Lax610153.Spines Lax610153.SegmentTrees

variable {ι : Type} {S : ι → Segment} {T : Finset ι} {W : Finset Site} {k : ℕ}
  {f g : ℤ → ℝ} {U : Region → Finset Site} {fixed : Site → Prop} {label : Site → Color}
  {F : Region} {L : Set Region}

/-- A clipped leaf has index zero. The induction bisects at actual grid
lines, keeping all the extra lines needed at any one step within budget. -/
theorem leaf_zero (hf : StrictMono f) (hg : StrictMono g) (flat : cellClose W fixed label)
    (small : ∀ G, Network f g W S T k G → allShort G fixed label) (A : Finset Site)
    (cost : sides (mosaic f g A) ≤ k) (safe : sparse S T (mosaic f g A)) :
    ∀ c, compatible (edge (W ∩ A)) fixed label c → circulation (W ∩ A) c = 0 := by
  apply bisect_cells_combined (W ∩ A) (fun B =>
    ∀ c, compatible (edge B) fixed label c → circulation B c = 0)
  · intro B sub sz
    rcases B.eq_empty_or_nonempty with rfl | ne
    · simp [circulation]
    obtain ⟨p,rfl⟩ := Finset.card_eq_one.mp (sz.antisymm (Finset.card_pos.mpr ne))
    have mem := sub (Finset.mem_singleton_self p)
    exact fun _ hc => index_cell p (flat p (Finset.mem_inter.mp mem).1)
      (small _ (single_network hf hg k safe mem)) hc
  · intro B sub L R eq apart axes left right c hc
    subst B
    exact index_two apart (small _ (leaf_network hf hg cost safe sub axes)) hc left right

/-- Index induction down all clipped regions, including regions with
holes, multiple components and contacts of opposite quadrants. -/
theorem tree_zero (hf : StrictMono f) (hg : StrictMono g) (flat : cellClose W fixed label)
    (small : ∀ G, Network f g W S T k G → allShort G fixed label)
    (tree : GridTree f g U k F L)
    (safe : ∀ i ∈ T, ∀ x ∈ points (S i), ∀ K ∈ L, x ∈ K → x ∈ interior K)
    (leaf : ∀ K ∈ L, sparse S T K) :
    ∀ c, compatible (edge (W ∩ U F)) fixed label c → circulation (W ∩ U F) c = 0 := by
  induction tree with
  | leaf P reg budget grid =>
    exact leaf_zero hf hg flat small _ (by rwa [grid]) (by rw [grid]; exact leaf P rfl)
  | split P J Y reg ne cover apart budget grid below ih =>
    obtain ⟨parts,dis⟩ := grid_children hf hg grid (fun Q hQ => (grid_root (below Q hQ)).2.2)
      cover apart
    have eq : W ∩ U P = J.biUnion (fun Q => W ∩ U Q) := by
      rw [← parts]
      ext x
      simp only [Finset.mem_inter, Finset.mem_biUnion]
      exact ⟨fun ⟨hw,Q,hQ,hx⟩ => ⟨Q,hQ,hw,hx⟩,fun ⟨Q,hQ,hw,hx⟩ => ⟨hw,Q,hQ,hx⟩⟩
    have net := split_network hf hg W apart below ((Nat.le_add_left _ _).trans budget) safe
    rw [eq]
    intro c hc
    apply index_partition J (fun Q => W ∩ U Q) _ (small _ net) hc
    · intro Q hQ
      exact ih Q hQ (fun i hi x hx K hK => safe i hi x hx K (Set.mem_iUnion₂.mpr ⟨Q,hQ,hK⟩))
        (fun K hK => leaf K (Set.mem_iUnion₂.mpr ⟨Q,hQ,hK⟩))
    · intro Q hQ R hR neq
      exact (dis hQ hR neq).mono Finset.inter_subset_right Finset.inter_subset_right

/-- Nonzero root index forces a separated pair in one of the bounded
networks. The only isolation input is the original representative tree. -/
theorem winding_network (hf : StrictMono f) (hg : StrictMono g)
    (tree : GridTree f g U k F L) (leaf : ι → Region)
    (inj : Set.InjOn leaf (T : Set ι))
    (iso : ∀ i ∈ T, leaf i ∈ L ∧ points (S i) ⊆ interior (leaf i))
    (sub : W ⊆ U F) (flat : cellClose W fixed label)
    (onRim : ∀ x y, edge W x y → fixed x ∧ fixed y)
    (short : ∀ x y, edge W x y → near (label x) (label y))
    (degree : circulation W label ≠ 0) :
    ∃ G, Network f g W S T k G ∧ ¬allShort G fixed label := by
  by_contra! small
  have safe : ∀ i ∈ T, ∀ x ∈ points (S i), ∀ K ∈ L, x ∈ K → x ∈ interior K :=
    fun i hi _ hx => isolated_point_safe (grid_forget tree) (iso i hi).1 ((iso i hi).2 hx)
  have single : ∀ K ∈ L, sparse S T K := by
    intro K hK
    have owner (i : ι) (hi : i ∈ T) (hit : (K ∩ points (S i)).Nonempty) : K = leaf i := by
      obtain ⟨x,hx,rep⟩ := hit
      by_contra other
      exact Set.disjoint_left.mp ((tree_leaf_partition (grid_forget tree)).2 hK (iso i hi).1 other)
        (safe i hi x rep K hK hx) ((iso i hi).2 rep)
    apply Finset.card_le_one_iff.mpr
    intro i j hi hj
    obtain ⟨mi,xi⟩ := Finset.mem_filter.mp hi
    obtain ⟨mj,xj⟩ := Finset.mem_filter.mp hj
    exact inj mi mj ((owner i mi xi).symm.trans (owner j mj xj))
  have zero := tree_zero hf hg flat small tree safe single label
  rw [Finset.inter_eq_left.mpr sub] at zero
  exact degree (zero ⟨fun _ _ => rfl,fun x y e =>
    ⟨short x y e,fun off => (off (onRim x y e).1).elim⟩⟩)

end Lax610153Proofs
