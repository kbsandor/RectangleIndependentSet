import Lax610153.WeightOperations
import Lax610153.Dissection
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
---
title: Weighted rectangles and dissection after ranking
type: definition
---
`Lax610153Proofs.rectangle_approximation` proves correctness and counts
weight additions and comparisons for the finite search on integer
weights. The binary program with a separate input-length bound is
`Lax610153Proofs.faster_rectangle_time_of_valid`. These two cost models
are distinguished throughout. The five grid stages and their summed
allowances are proved in `Lax610153Proofs.rectangle_stage_programs`.
A single execution including assembly of all stage tapes in the
mixed cost model remains unproved.

`Lax610153Proofs.rectangle_dissection` proves the geometric claim on the
ranked input. The same width works for every instance, independent
subfamily and enclosing frame. The tolerance header is rounded down.
-/
namespace Lax610153.RectangleTheorems
open Lax610153.Ranking Lax610153.Definitions Lax610153.Regions
open Lax610153.Dissection Lax263307.WeightedIndependentSet

def Approximation : Prop :=
  ∃ C : ℕ, ∀ ε : ℝ, 0 < ε → ε < 1 →
    let k := ⌈1/ε⌉₊
    ∀ {n : ℕ} (a : Bool) (B : Fin n → Box ℚ) (w : Fin n → ℕ),
      (∀ i, validBox a (B i)) →
      let v := fun i => (w i : ℚ)
      let S := Faster.rectangles (1/(k : ℚ)) a B v
      let run := WeightOperations.search (FastLift.width k) v a B
      run.1 = S ∧ Independent a B S ∧
      (∀ U : Family n, Independent a B U → (1-ε) * (weight v U : ℝ) ≤ weight v S) ∧
      (2 ≤ n → run.2 ≤ n^(2^(C*k*Nat.log 2 k)))

def DissectionAfterRanking : Prop :=
  ∃ C : ℕ, ∀ ε : ℝ, 0 < ε → ε < 1 →
    let k := ⌈1/ε⌉₊
    ∃ W : ℕ, W ≤ 2^(C*k*Nat.log 2 k) ∧
      ∀ {n : ℕ} (a : Bool) (B : Fin n → Box ℚ) (w : Fin n → ℚ),
        (∀ i, validBox a (B i)) → (∀ i, 0 ≤ w i) →
        ∀ F, IsFrame (rankBox a B) F → ∀ U : Family n, Independent a B U →
          ∃ T ⊆ U, (1-ε) * (weight w U : ℝ) ≤ weight w T ∧
            Isolates (rankBox a B) W F T

end Lax610153.RectangleTheorems
