import Lax610153.Records
import Lax610153.WeightedAlgorithm
import Lax610153.BitStacks
import Lax610153.Computing

/-!
---
title: The binary running-time claim of Section 3
type: definition
---
One finite program works for the entire indexed input class. On the
small branch the exponential factor is outside the polynomial. On the
table branch the same constant bounds both exponents. Outputs are
duplicate-free lists of input indices in any order.
The input header gives the row count, touch flag and tolerance.
Coordinates and weights use sign and binary magnitudes in lowest terms.
The input length counts one or more bits per magnitude and one sign per rational.
-/
namespace Lax610153.BinaryTime
open Lax610153.BitTree Lax610153.Computing Lax610153.Ranking

def encodeRat (x : ℚ) : T :=
  .p (flag (decide (x.num < 0))) (.p (binary x.num.natAbs) (binary x.den))

def encodeBox (b : Box ℚ) : T :=
  .p (encodeRat b.x.lo) (.p (encodeRat b.x.hi) (.p (encodeRat b.y.lo) (encodeRat b.y.hi)))

def encodeRows : List (Box ℚ × ℚ) → T
  | [] => .z
  | (b,x)::rest => .p (.p (encodeBox b) (encodeRat x)) (encodeRows rest)

def ratBits (x : ℚ) := 1 + (Nat.log 2 x.num.natAbs + 1) + (Nat.log 2 x.den + 1)

def rowBits (p : Box ℚ × ℚ) :=
  ratBits p.1.x.lo + ratBits p.1.x.hi + ratBits p.1.y.lo + ratBits p.1.y.hi + ratBits p.2

variable {n : ℕ}

def input (ε : ℚ) (a : Bool) (B : Fin n → Box ℚ) (v : Fin n → ℚ) : T :=
  .p (unary n) (.p (flag a) (.p (encodeRat ε) (encodeRows (List.ofFn fun i => (B i,v i)))))

def inputLength (ε : ℚ) (B : Fin n → Box ℚ) (v : Fin n → ℚ) : ℕ :=
  1 + n + ratBits ε + ((List.ofFn fun i => (B i,v i)).map rowBits).sum

end Lax610153.BinaryTime

namespace Lax610153.BinaryTime
open Lax610153.BitTree Lax610153.BitStacks Lax610153.Computing
open Lax610153.Definitions Lax610153.Dissection Lax610153.WeightedAlgorithm
open Lax610153.Ranking Lax263307.WeightedIndependentSet

def accuracy (ε : ℚ) := max 1 ⌈1 / ε⌉₊

def allowance (d n W N : ℕ) :=
  (if n < W then 2 ^ n else n ^ (d * W)) * (N+2)^d

def BinaryTimeTheorem : Prop :=
  ∃ (p : Code) (d : ℕ), 0 < d ∧
    ∀ {n : ℕ} (ε : ℚ) (a : Bool) (B : Fin n → Box ℚ) (v : Fin n → ℚ),
    0 < ε → (∀ i, proper (B i)) → (∀ i, 0 ≤ v i) →
    let S := independentSet ε a B v
    let W := width (accuracy ε)
    let N := inputLength ε B v
    ∃ (out : T) (t : ℕ), Rep S out ∧
      Runs p (initial (bits (input ε a B v))) (initial (bits out)) t ∧
      t ≤ allowance d n W N ∧
      (2 ≤ n → t ≤ n ^ (d * W) * (N+2)^d) ∧
      Independent a B S ∧
      ∀ U : Family n, Independent a B U → (1-ε)*weight v U ≤ weight v S

end Lax610153.BinaryTime

namespace Lax610153.BinaryTime
open Lax610153.Ranking Lax610153.Definitions Lax610153.Dissection

def scans (n W : ℕ) := if n < W then 2 ^ n else 1

def base (n W N : ℕ) := (if n < W then 1 else n ^ W) * (N+2)

structure Instance where
  n : ℕ
  error : ℚ
  touch : Bool
  boxes : Fin n → Box ℚ
  weights : Fin n → ℚ
  positive : 0 < error
  valid : ∀ i, proper (boxes i)
  nonnegative : ∀ i, 0 ≤ weights i

def Instance.budget (i : Instance) := width (accuracy i.error)
def Instance.length (i : Instance) := inputLength i.error i.boxes i.weights
def Instance.tape (i : Instance) := input i.error i.touch i.boxes i.weights

end Lax610153.BinaryTime
