import Lax610153.BinaryTime

/-!
---
title: Theorem 1 for a fixed real tolerance
type: definition
---
For each error tolerance, the reciprocal of the rounded-up integer
parameter is a fixed header field. Its cost is absorbed in the exponent.
The input length here counts the box rows, with their weights. The
factor max n 2 includes the empty and singleton cases.
-/
namespace Lax610153.MainTime
open Lax610153.BinaryTime Lax610153.BitTree Lax610153.BitStacks
open Lax610153.Computing Lax610153.Definitions Lax610153.Ranking
open Lax610153.WeightedAlgorithm Lax263307.WeightedIndependentSet

def instanceLength {n : ℕ} (B : Fin n → Box ℚ) (v : Fin n → ℚ) :=
  1 + n + ((List.ofFn fun i => (B i,v i)).map rowBits).sum

def exponent (C k : ℕ) := 2 ^ (2 ^ (C*k*(Nat.log 2 k + 1)))

def TheoremOne : Prop :=
  ∃ (p : Code) (C d : ℕ), 0 < C ∧ 0 < d ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 →
    let k := ⌈1 / ε⌉₊
    let δ := 1 / (k : ℚ)
    ∀ {n : ℕ} (a : Bool) (B : Fin n → Box ℚ) (v : Fin n → ℚ),
    (∀ i, proper (B i)) → (∀ i, 0 ≤ v i) →
    let S := independentSet δ a B v
    let N := instanceLength B v
    ∃ (out : T) (t : ℕ), Rep S out ∧
      Runs p (initial (bits (input δ a B v))) (initial (bits out)) t ∧
      t ≤ (max n 2) ^ exponent C k * (N+2)^d ∧
      Independent a B S ∧
      ∀ U : Family n, Independent a B U → (1-ε) * (weight v U : ℝ) ≤ weight v S

end Lax610153.MainTime
