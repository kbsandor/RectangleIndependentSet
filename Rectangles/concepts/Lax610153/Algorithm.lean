import Lax610153.CappedWidth
import Lax610153.GridDescriptions
import Lax610153.Tabulation
import Mathlib.Data.Rat.Floor

/-!
---
title: The ranked rectangle algorithm
type: definition
---
The integer accuracy parameter k corresponds to error 1/k. First
compare the width with the input size by capped arithmetic. The
exhaustive branch avoids constructing any description table.
-/
namespace Lax610153.Algorithm

open Lax610153.Definitions Lax610153.Ranking Lax610153.GridDescriptions
open Lax610153.CappedWidth Lax610153.DynamicProgram Lax610153.Tabulation

def rectangles {n : ℕ} (k : ℕ) (touch : Bool) (B : Fin n → Box ℚ)
    (v : Fin n → ℚ) : Family n :=
  let R := rankBox touch B
  let W := cappedWidth n k
  if n < W then exhaustive (graph R) v else run (enumerate R W) W (graph R) v

/-- Rational accuracy is rounded up in the reciprocal. -/
def approximate {n : ℕ} (ε : ℚ) (touch : Bool) (B : Fin n → Box ℚ)
    (v : Fin n → ℚ) : Family n :=
  rectangles (max 1 ⌈1 / ε⌉₊) touch B v

end Lax610153.Algorithm
