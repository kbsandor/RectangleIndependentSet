import Lax610153.SegmentReduction

/-!
---
title: The segment algorithm at a specified boundary budget
type: definition
---
The executable table uses the fixed rank order of all segment-box
endpoints. The comparison proof transfers the tree supplied by any
admissible choice of band functions to this order.
-/
namespace Lax610153.RefinedTable
open Lax610153.Definitions Lax610153.OriginalSegments Lax610153.SegmentReduction
open Lax610153.Ranking Lax610153.DynamicProgram Lax610153.GridDescriptions
open Lax610153.Tabulation Lax610153.WeightedAlgorithm

def select {n : ℕ} (W : ℕ) (touch : Bool) (S : Fin n → Segment) (w : Fin n → ℚ) : Family n :=
  let B := rankBox false (reduceBox touch S)
  let v := cleared w
  if n < W then exhaustive (graph B) v else run (enumerate B W) W (graph B) v

end Lax610153.RefinedTable
