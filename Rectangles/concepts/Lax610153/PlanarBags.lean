import Lax610153.SegmentTrees
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
---
title: The remaining planar graph statement for the rim argument
type: definition
---
Lines 875–889. Adjacency is geometric. The statement asks for
occurrence-connected bags on a tree. Its bound uses the depth of
a supplied spanning tree of the graph of a completed tiling.
-/
namespace Lax610153.PlanarBags
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking
open Lax610153.Spines

/-- Two different tiles are adjacent when they share an axis-parallel
segment of positive length. -/
def tileGraph (V : Finset Region) : SimpleGraph ↥V where
  Adj R Q := R ≠ Q ∧ ∃ e : Segment, points e ⊆ R.val ∩ Q.val
  symm := ⟨by
    rintro R Q ⟨ne,e,sub⟩
    exact ⟨ne.symm,e,fun p hp => ⟨(sub hp).2,(sub hp).1⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A tree decomposition records edge coverage and connected bag occurrences.
The bag assigned to a graph vertex is specified separately. -/
structure RimTreeDecomposition {N V : Type*} (G : SimpleGraph V) (T : SimpleGraph N)
    (bag : N → Finset V) : Prop where
  tree : T.IsTree
  connected : ∀ v, (T.induce {n | v ∈ bag n}).Preconnected
  covered : ∀ ⦃v w⦄, G.Adj v w → ∃ n, v ∈ bag n ∧ w ∈ bag n

/-- The bounded-depth planar decomposition needed for tiled boxes.
The number of cells in a grid description is unrestricted. -/
def TileBags : Prop :=
  ∀ (B : Box ℝ) (V : Finset Region), proper B → (⋃ T ∈ V, T) = boxSet B →
    (V : Set Region).PairwiseDisjoint interior →
    (∀ T ∈ V, IsRegion T ∧ IsConnected (interior T)) →
    ∀ (D : SimpleGraph ↥V) (root : ↥V) (d : ℕ), D ≤ tileGraph V → D.IsTree →
      (∀ x, ∃ p : D.Walk root x, p.IsPath ∧ p.length ≤ d) →
      ∃ (N : Type) (T : SimpleGraph N) (bag : N → Finset ↥V),
        Finite N ∧ RimTreeDecomposition (tileGraph V) T bag ∧
        (∀ a, ∃ z, a ∈ bag z) ∧ ∀ z, (bag z).card ≤ 3*(d+1)

end Lax610153.PlanarBags
