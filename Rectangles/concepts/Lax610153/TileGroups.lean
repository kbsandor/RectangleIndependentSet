import Lax610153.PlanarBags
import Mathlib.Analysis.Real.Sqrt

/-!
---
title: Connected groups of tiles and the separator bound
type: definition
---
A group is identified with a finite set of tiles and occupies their
union. A tile is adjacent to another along a segment of positive length.
`Lax610153Proofs.tile_separator` proves the square-root estimate directly
for every completed tiling. `Lax610153Proofs.grouped_version` applies it
to strip components and bounds the loss at group boundaries.
-/
namespace Lax610153.TileGroups
open Lax610153.Definitions Lax610153.PlanarBags
open scoped Classical

/-- The region occupied by the tiles in one group. -/
def tileUnion (A : Finset Region) : Region := ⋃ R ∈ A, R

/-- Every edge between different groups has at least one endpoint in D. -/
def Separated (V : Finset Region) (r : ℕ) : Prop :=
  ∃ D : Finset ↥V, ∃ groups : Finset (Finset ↥V),
    (D.card : ℝ) ≤ 48 * (V.card : ℝ) / √(r : ℝ) ∧
    groups.biUnion id = Finset.univ ∧
    (groups : Set (Finset ↥V)).PairwiseDisjoint id ∧
    (∀ A ∈ groups, A.Nonempty ∧ A.card ≤ r ∧
      ((tileGraph V).induce (A : Set ↥V)).Connected ∧
      ∀ ⦃a b⦄, a ∈ A → b ∉ A → (tileGraph V).Adj a b → a ∈ D ∨ b ∈ D) ∧
    groups.card ≤ V.card

end Lax610153.TileGroups
