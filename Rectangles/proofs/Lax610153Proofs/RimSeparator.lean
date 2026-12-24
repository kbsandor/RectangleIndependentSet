import Lax610153.PlanarBags
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Card

/-!
# The incident-bag separator of a tree decomposition

Revised TeX lines 883–897.
-/
namespace Lax610153Proofs
open Lax610153.PlanarBags
open SimpleGraph
open scoped Classical

variable {N V : Type*}

private abbrev withoutEdge (T : SimpleGraph N) (parent child : N) :=
  T.deleteEdges {s(parent,child)}

private theorem reachable_deleted_edge_cases {T : SimpleGraph N} (connected : T.Connected)
    (parent child z : N) :
    (withoutEdge T parent child).Reachable parent z ∨
      (withoutEdge T parent child).Reachable child z := by
  induction (T.reachable_iff_reflTransGen parent z).mp (connected parent z) with
  | refl => exact Or.inl .rfl
  | @tail u v _ adj ih =>
    by_cases edge : s(u,v) = s(parent,child)
    · rcases (Sym2.mk_eq_mk_iff (p := (u,v)) (q := (parent,child))).mp edge with forward | backward
      · have eq : v = child := congrArg Prod.snd forward
        rw [eq]
        exact Or.inr .rfl
      · have eq : v = parent := congrArg Prod.snd backward
        rw [eq]
        exact Or.inl .rfl
    · have keep : (withoutEdge T parent child).Adj u v := deleteEdges_adj.mpr ⟨adj,edge⟩
      exact ih.imp (fun path => path.trans keep.reachable) (fun path => path.trans keep.reachable)

/-- Deleting a tree edge gives the two components containing its endpoints. -/
theorem tree_edge_components {T : SimpleGraph N} (tree : T.IsTree)
    {parent child : N} (edge : T.Adj parent child) (z : N) :
    ((T.deleteEdges {s(parent,child)}).Reachable parent z ∨
      (T.deleteEdges {s(parent,child)}).Reachable child z) ∧
    ¬ ((T.deleteEdges {s(parent,child)}).Reachable parent z ∧
      (T.deleteEdges {s(parent,child)}).Reachable child z) := by
  refine ⟨reachable_deleted_edge_cases tree.connected parent child z,?_⟩
  rintro ⟨left,right⟩
  have bridge := isAcyclic_iff_forall_adj_isBridge.mp tree.isAcyclic edge
  exact isBridge_iff.mp bridge (left.trans right.symm)

/-- Two bag locations are on opposite sides of a designated tree edge. -/
def acrossTreeEdge (T : SimpleGraph N) (parent child x y : N) : Prop :=
  ((T.deleteEdges {s(parent,child)}).Reachable parent x ∧
    (T.deleteEdges {s(parent,child)}).Reachable child y) ∨
  ((T.deleteEdges {s(parent,child)}).Reachable child x ∧
    (T.deleteEdges {s(parent,child)}).Reachable parent y)

private theorem not_reachable_across {T : SimpleGraph N} (tree : T.IsTree)
    {parent child x y : N} (edge : T.Adj parent child)
    (across : acrossTreeEdge T parent child x y) :
    ¬ (withoutEdge T parent child).Reachable x y := by
  have bridge := isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp tree.isAcyclic edge)
  intro path
  rcases across with ⟨left,right⟩ | ⟨right,left⟩
  · exact bridge (left.trans (path.trans right.symm))
  · exact bridge (left.trans (path.symm.trans right.symm))

private theorem incident_of_occurrence_crossing {T : SimpleGraph N} {bag : N → Finset V}
    {parent child x y : N} {v : V} (connected : (T.induce {n | v ∈ bag n}).Preconnected)
    (atX : v ∈ bag x) (atY : v ∈ bag y)
    (apart : ¬ (withoutEdge T parent child).Reachable x y) :
    v ∈ bag parent ∧ v ∈ bag child := by
  let I : Set N := {n | v ∈ bag n}
  obtain ⟨p⟩ := connected (⟨x,atX⟩ : I) (⟨y,atY⟩ : I)
  let q : T.Walk x y := p.map (SimpleGraph.Embedding.induce I).toHom
  have used : s(parent,child) ∈ q.edges := q.mem_edges_of_not_reachable_deleteEdges apart
  have occurs {n : N} (hn : n ∈ q.support) : v ∈ bag n := by
    rw [show q.support = p.support.map Subtype.val from Walk.support_map (SimpleGraph.Embedding.induce I).toHom p] at hn
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hn
    exact a.property
  exact ⟨occurs (q.fst_mem_support_of_mem_edges used),occurs (q.snd_mem_support_of_mem_edges used)⟩

/-- Every crossing adjacency has an endpoint in both incident bags.
In particular one endpoint is in the parent bag. -/
theorem incident_bag_separator {G : SimpleGraph V} {T : SimpleGraph N} {bag : N → Finset V}
    (decomp : RimTreeDecomposition G T bag) {home : V → N}
    (assigned : ∀ v, v ∈ bag (home v)) {parent child : N} (treeEdge : T.Adj parent child)
    {v w : V} (adj : G.Adj v w) (across : acrossTreeEdge T parent child (home v) (home w)) :
    (v ∈ bag parent ∧ v ∈ bag child) ∨ (w ∈ bag parent ∧ w ∈ bag child) := by
  have apart := not_reachable_across decomp.tree treeEdge across
  obtain ⟨z,hv,hw⟩ := decomp.covered adj
  by_cases reach : (withoutEdge T parent child).Reachable (home v) z
  · have other : ¬ (withoutEdge T parent child).Reachable (home w) z :=
      fun path => apart (reach.trans path.symm)
    exact Or.inr (incident_of_occurrence_crossing (decomp.connected w) (assigned w) hw other)
  · exact Or.inl (incident_of_occurrence_crossing (decomp.connected v) (assigned v) hv reach)

/-- Only vertices of the incident separator that meet a crossing edge
are needed to support the boundary between the two tile families. -/
noncomputable def crossingSupport [DecidableEq V] (G : SimpleGraph V) (T : SimpleGraph N)
    (bag : N → Finset V) (home : V → N) (parent child : N) : Finset V :=
  (bag parent ∩ bag child).filter fun v =>
    ∃ w, G.Adj v w ∧ acrossTreeEdge T parent child (home v) (home w)

/-- The crossing support is a vertex cover of all crossing adjacencies
and is bounded in size by either incident bag. -/
theorem crossing_support_bound [DecidableEq V] {G : SimpleGraph V} {T : SimpleGraph N}
    {bag : N → Finset V} (decomp : RimTreeDecomposition G T bag) {home : V → N}
    (assigned : ∀ v, v ∈ bag (home v)) {parent child : N} (treeEdge : T.Adj parent child) :
    (crossingSupport G T bag home parent child).card ≤ min (bag parent).card (bag child).card ∧
    ∀ v w, G.Adj v w → acrossTreeEdge T parent child (home v) (home w) →
      v ∈ crossingSupport G T bag home parent child ∨
        w ∈ crossingSupport G T bag home parent child := by
  have sub : crossingSupport G T bag home parent child ⊆ bag parent ∩ bag child :=
    Finset.filter_subset _ _
  have first : crossingSupport G T bag home parent child ⊆ bag parent :=
    fun _ hv => (Finset.mem_inter.mp (sub hv)).1
  have second : crossingSupport G T bag home parent child ⊆ bag child :=
    fun _ hv => (Finset.mem_inter.mp (sub hv)).2
  refine ⟨le_min (Finset.card_le_card first) (Finset.card_le_card second),?_⟩
  intro v w adj across
  have reverse : acrossTreeEdge T parent child (home w) (home v) :=
    across.elim (fun h => Or.inr h.symm) (fun h => Or.inl h.symm)
  rcases incident_bag_separator decomp assigned treeEdge adj across with hv | hw
  · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr hv,w,adj,across⟩)
  · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr hw,v,adj.symm,reverse⟩)

/-- The bag of a triangular face is the union of the vertex supports
of its three root paths. -/
def threePathBag [DecidableEq V] {G : SimpleGraph V} {root a b c : V}
    (pa : G.Walk root a) (pb : G.Walk root b) (pc : G.Walk root c) : Finset V :=
  pa.support.toFinset ∪ pb.support.toFinset ∪ pc.support.toFinset

/-- Each arm contributes at most depth plus one bag vertices. -/
theorem three_path_bag_card [DecidableEq V] {G : SimpleGraph V} {root a b c : V}
    (pa : G.Walk root a) (pb : G.Walk root b) (pc : G.Walk root c)
    {depth : ℕ} (ha : pa.length ≤ depth) (hb : pb.length ≤ depth) (hc : pc.length ≤ depth) :
    (threePathBag pa pb pc).card ≤ 3 * (depth + 1) := by
  have arm {x : V} (p : G.Walk root x) (le : p.length ≤ depth) :
      p.support.toFinset.card ≤ depth + 1 := by
    calc
      _ ≤ p.support.length := List.toFinset_card_le _
      _ = p.length + 1 := p.length_support
      _ ≤ depth + 1 := Nat.add_le_add_right le 1
  unfold threePathBag
  have left := (Finset.card_union_le pa.support.toFinset pb.support.toFinset).trans
    (Nat.add_le_add (arm pa ha) (arm pb hb))
  have all := (Finset.card_union_le (pa.support.toFinset ∪ pb.support.toFinset) pc.support.toFinset).trans
    (Nat.add_le_add left (arm pc hc))
  omega

end Lax610153Proofs
