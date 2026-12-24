import Lax610153.MainTime

/-!
---
title: Rectangle tabulation with a supplied capped boundary budget
type: definition
---
The extra header field gives the smaller of the actual boundary budget
and the row count plus one. This is sufficient to choose the exhaustive
or table branch. The algorithm uses the fixed ranks of the input.
-/
namespace Lax610153.FastTime
open Lax610153.BitTree Lax610153.Computing Lax610153.Ranking Lax610153.Definitions
open Lax610153.BinaryTime Lax610153.WeightedAlgorithm
open Lax610153.GridDescriptions Lax610153.DynamicProgram Lax610153.Tabulation

def input {n : ℕ} (W : ℕ) (a : Bool) (B : Fin n → Box ℚ) (w : Fin n → ℚ) : T :=
  .p (unary n) (.p (flag a) (.p (unary (min (n+1) W)) (encodeRows (List.ofFn fun i => (B i,w i)))))

def inputLength {n : ℕ} (W : ℕ) (B : Fin n → Box ℚ) (w : Fin n → ℚ) : ℕ :=
  MainTime.instanceLength B w + min (n+1) W

def select {n : ℕ} (W : ℕ) (a : Bool) (B : Fin n → Box ℚ) (w : Fin n → ℚ) : Family n :=
  let R := rankBox a B
  let v := cleared w
  if n < W then exhaustive (graph R) v else run (enumerate R W) W (graph R) v

end Lax610153.FastTime
