import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat

/-!
# Diameter bound for the rim graph

In the graph from revised TeX lines 873–878, the added tiles cover all
but the exceptional vertices by their closed neighborhoods.
-/

namespace Lax610153Proofs

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {x y : V}

private theorem shortest_walk_index_distance (p : G.Walk x y)
    (shortest : p.length = G.dist x y) {i j : ℕ} (order : i ≤ j) (inside : j ≤ p.length) :
    j - i = G.dist (p.getVert i) (p.getVert j) := by
  have segment := ((p.drop i).isSubwalk_take (j - i)).trans (p.isSubwalk_drop i)
  have index : i + (j - i) = j := by omega
  have length : j - i ≤ p.length - i := by omega
  simpa only [Walk.take_length, Walk.drop_length, Walk.drop_getVert, index, inf_of_le_left length]
    using G.length_eq_dist_of_subwalk shortest segment

private theorem rim_edist_le_one {z v : V} (inside : v ∈ G.ball z 2) :
    G.edist z v ≤ 1 := by
  rw [G.ball_two] at inside
  rcases Set.mem_insert_iff.mp inside with eq | adj
  · exact edist_le_one_iff_adj_or_eq.mpr (Or.inr eq.symm)
  · exact edist_le_one_iff_adj_or_eq.mpr (Or.inl adj)

/-- The closed neighborhood of a vertex contains at most three positions of a
shortest walk. Mathlib's open ball of radius two is this closed neighborhood. -/
theorem shortest_walk_closed_neighborhood (p : G.Walk x y) (shortest : p.length = G.dist x y)
    (z : V) :
    ((range (p.length + 1)).filter (fun i => p.getVert i ∈ G.ball z 2)).card ≤ 3 := by
  let I := (range (p.length + 1)).filter (fun i => p.getVert i ∈ G.ball z 2)
  change I.card ≤ 3
  by_cases nonempty : I.Nonempty
  · let first := I.min' nonempty
    have firstNear : p.getVert first ∈ G.ball z 2 := (mem_filter.mp (I.min'_mem nonempty)).2
    have inside : I ⊆ Icc first (first + 2) := by
      intro j hj
      have order : first ≤ j := I.min'_le j hj
      obtain ⟨index, near⟩ := mem_filter.mp hj
      have firstBound : G.edist (p.getVert first) z ≤ 1 := by
        rw [edist_comm]
        exact rim_edist_le_one firstNear
      have bound : G.edist (p.getVert first) (p.getVert j) ≤ 2 :=
        (G.edist_triangle (u := p.getVert first) (v := z) (w := p.getVert j)).trans
          (add_le_add firstBound (rim_edist_le_one near))
      have dist : G.dist (p.getVert first) (p.getVert j) ≤ 2 := by
        simpa [SimpleGraph.dist] using ENat.toNat_le_toNat bound (by simp)
      have gap := shortest_walk_index_distance p shortest order (Nat.lt_succ_iff.mp (mem_range.mp index))
      exact mem_Icc.mpr ⟨order, by omega⟩
    exact (card_le_card inside).trans (by rw [Nat.card_Icc]; omega)
  · simp [Finset.not_nonempty_iff_eq_empty.mp nonempty]

/-- Count all vertices of a shortest walk by closed neighborhoods of rim
vertices and by exceptional vertices. The path is injective in its positions. -/
theorem rim_shortest_walk_vertices_le (p : G.Walk x y) (shortest : p.length = G.dist x y)
    (A E : Finset V) (cover : ∀ v, v ∉ E → ∃ z ∈ A, v ∈ G.ball z 2) :
    p.length + 1 ≤ 3 * A.card + E.card := by
  let indices := range (p.length + 1)
  let exceptional := indices.filter (fun i => p.getVert i ∈ E)
  let nearby (z : V) := indices.filter (fun i => p.getVert i ∈ G.ball z 2)
  have path := p.isPath_of_length_eq_dist shortest
  have exceptions : exceptional.card ≤ E.card := by
    apply card_le_card_of_injOn p.getVert
    · intro i hi
      exact (mem_filter.mp hi).2
    · intro i hi j hj eq
      exact path.getVert_injOn
        (Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hi).1))
        (Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hj).1)) eq
  have neighborhood : (A.biUnion nearby).card ≤ A.card * 3 :=
    card_biUnion_le_card_mul A nearby 3 fun z _ => shortest_walk_closed_neighborhood p shortest z
  have covered : indices ⊆ A.biUnion nearby ∪ exceptional := by
    intro i hi
    apply mem_union.mpr
    by_cases hex : p.getVert i ∈ E
    · exact Or.inr (mem_filter.mpr ⟨hi, hex⟩)
    · obtain ⟨z, hz, near⟩ := cover (p.getVert i) hex
      exact Or.inl (mem_biUnion.mpr ⟨z, hz, mem_filter.mpr ⟨hi, near⟩⟩)
  calc
    p.length + 1 = indices.card := (card_range _).symm
    _ ≤ (A.biUnion nearby ∪ exceptional).card := card_le_card covered
    _ ≤ (A.biUnion nearby).card + exceptional.card := card_union_le _ _
    _ ≤ 3 * A.card + E.card := by omega

/-- The rim graph has diameter at most three times the number of added tiles
plus the number of exceptional tiles. -/
theorem rim_diameter_le (connected : G.Connected) (A E : Finset V) {g : ℕ}
    (exceptions : E.card ≤ g) (cover : ∀ v, v ∉ E → ∃ z ∈ A, v ∈ G.ball z 2) :
    G.diam ≤ 3 * A.card + g := by
  have : Nonempty V := connected.nonempty
  obtain ⟨u, v, diameter⟩ := G.exists_dist_eq_diam
  obtain ⟨p, shortest⟩ := connected.exists_walk_length_eq_dist u v
  have count := rim_shortest_walk_vertices_le p shortest A E cover
  omega

end Lax610153Proofs
