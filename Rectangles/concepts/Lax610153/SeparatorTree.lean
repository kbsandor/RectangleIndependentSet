import Mathlib.Analysis.Real.Sqrt

/-!
---
title: Sizes in balanced separator recursion
type: definition
---
A balanced separator gives the local bound at one node. A finite
recursion records the two counts at each node: its initial size and
its total number of removed vertices.
-/

namespace Lax610153.SeparatorTree

/-- The list at a split records each child's initial size and total removals. -/
inductive Recursion (r : ℕ) (C : ℝ) : ℕ → ℕ → Prop
  | small {v : ℕ} (atMost : v ≤ r) : Recursion r C v 0
  | split {v d : ℕ} (children : List (ℕ × ℕ)) (large : r < v)
      (localCost : (d : ℝ) ≤ C * √(v : ℝ))
      (balance : ∀ p ∈ children, 3*p.1 ≤ 2*v)
      (mass : (children.map Prod.fst).sum ≤ v)
      (next : ∀ p ∈ children, Recursion r C p.1 p.2) :
      Recursion r C v (d + (children.map Prod.snd).sum)

end Lax610153.SeparatorTree
