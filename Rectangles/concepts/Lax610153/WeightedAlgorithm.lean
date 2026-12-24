import Lax610153.Algorithm
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
---
title: Solving after clearing weight denominators
type: definition
---
Precompute the common multiple of all denominators. Store the
scaled integers in a vector so a weight lookup uses a single
entry. The table interface accepts rational weights.
-/
namespace Lax610153.WeightedAlgorithm
open Lax610153.Definitions Lax610153.Ranking Lax610153.Algorithm

def commonDen {n : ℕ} (v : Fin n → ℚ) : ℕ := ∏ i, (v i).den

def integral {n : ℕ} (v : Fin n → ℚ) : Vector ℤ n :=
  let M : ℚ := commonDen v
  Vector.ofFn fun i => (M * v i).num

def cleared {n : ℕ} (v : Fin n → ℚ) : Fin n → ℚ :=
  let u := integral v
  fun i => (u.get i : ℚ)

/-- Return a set of input indices. True allows boundary contact. -/
def independentSet {n : ℕ} (ε : ℚ) (touch : Bool) (B : Fin n → Box ℚ)
    (v : Fin n → ℚ) : Family n :=
  approximate ε touch B (cleared v)

end Lax610153.WeightedAlgorithm
