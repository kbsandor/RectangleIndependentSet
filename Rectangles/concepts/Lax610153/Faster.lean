import Lax610153.FastTime
import Lax610153.RefinedTable
import Lax610153.FastLift
import Lax610153.CappedWidth

/-!
---
title: Executable faster rectangle and segment algorithms
type: definition
---
Both calls take a positive rational tolerance and return original
indices. The budget is saturated at one above the input size.
-/
namespace Lax610153.Faster
open Lax610153.FastLift Lax610153.CappedWidth Lax610153.BinaryTime
open Lax610153.Definitions Lax610153.Ranking

/-- Compute the cap before taking the binary ceiling. -/
def boundary (n k e : ℕ) : ℕ :=
  let cap := n+1
  let p := cappedPow cap (Lax610153.Versions.base (s k)) (m k)
  let z := cappedMul cap p (m k * s k)
  let t := cappedPow cap z 8712
  cappedPow cap (2 ^ Nat.clog 2 t) e

def rectangles {n : ℕ} (ε : ℚ) (touch : Bool) (B : Fin n → Box ℚ)
    (w : Fin n → ℚ) : Family n :=
  FastTime.select (boundary n (accuracy ε) 130) touch B w

def segments {n : ℕ} (ε : ℚ) (touch : Bool) (S : Fin n → OriginalSegments.Segment)
    (w : Fin n → ℚ) : Family n :=
  RefinedTable.select (boundary n (accuracy ε) 17) touch S w

end Lax610153.Faster
