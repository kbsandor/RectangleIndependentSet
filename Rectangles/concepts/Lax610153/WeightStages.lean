import Lax610153.WeightOperations
import Lax610153.Records
import Lax610153.Mask

/-!
---
title: Weight-free stages of the rectangle algorithm
type: definition
---
The stage tape contains ranks and index families only. Weight sums are
formed and compared separately when selecting among a row's candidates.
`Lax610153Proofs.rectangle_stage_programs` bounds the five stages and the
sum of their allowances with the weight-operation count. It does not
verify assembly of the tapes in a single mixed-cost execution.
-/
namespace Lax610153.WeightStages

open Lax610153.Ranking Lax610153.Definitions Lax610153.Tabulation
open Lax610153.GridDescriptions

/-- The working coordinates fit in the ordinal grid. -/
def rankedCoordinates {n : ℕ} (R : Fin n → Box ℕ) : Prop :=
  ∀ i, (R i).x.lo < 2*n ∧ (R i).x.hi < 2*n ∧ (R i).y.lo < 2*n ∧ (R i).y.hi < 2*n

/-- Input already encoded on the ordinal grid, before endpoint ties
are broken. The sign convention allows any integer coordinate with this
magnitude, since a translation does not affect the ranking. -/
def smallGridBox (n : ℕ) (B : Box ℚ) : Prop :=
  let small := fun q : ℚ => q.den = 1 ∧ q.num.natAbs < 2*n
  small B.x.lo ∧ small B.x.hi ∧ small B.y.lo ∧ small B.y.hi

def rankInput {n : ℕ} (a : Bool) (B : Fin n → Box ℚ) :=
  (n, a, List.ofFn B)

def tableInput {n : ℕ} (W : ℕ) (R : Fin n → Box ℕ) (T : Table n) (X : Family n) :=
  (n, W, List.ofFn R, T, X)

def tableOutput {n : ℕ} (W : ℕ) (R : Fin n → Box ℕ) (T : Table n) (X : Family n) :=
  let D := enumerate R W
  (Lax610153.DynamicProgram.states D, WeightOperations.candidates D W (graph R) T X)

def controlInput {n : ℕ} (W : ℕ) (R : Fin n → Box ℕ) (T : Table n)
    (X : Family n) (layer : ℕ) (winner : Family n) :=
  (tableInput W R T X, layer, winner)

def controlOutput {n : ℕ} (W : ℕ) (R : Fin n → Box ℕ) (T : Table n)
    (X : Family n) (layer : ℕ) (winner : Family n) :=
  ((DynamicProgram.states (enumerate R W)).filter fun Y => Y.card = layer+1,
    insert (X,winner) T)

def maskInput {n : ℕ} (R : Fin n → Box ℕ) (m : ℕ) :=
  (n, List.ofFn R, Lax610153.Computing.Bin.mk m)

def maskOutput {n : ℕ} (R : Fin n → Box ℕ) (m : ℕ) :=
  let X := Lax610153.Mask.subset n m
  (Lax610153.Computing.Bin.mk (m+1), decide ((graph R).IsIndepSet X), X)

def choiceInput {n : ℕ} (A B : Family n) (less equal : Bool) :=
  (n, A, B, less, equal)

def choiceOutput {n : ℕ} (A B : Family n) (less equal : Bool) : Family n :=
  if less = true ∨ (equal = true ∧ A.sort (· ≤ ·) < B.sort (· ≤ ·)) then B else A

/-- One callback per table row, plus the root query. -/
def tableStageCount {n : ℕ} (D : DynamicProgram.Descriptions n) : ℕ :=
  1 + ∑ j ∈ Finset.range (n-1), ((DynamicProgram.states D).filter fun X => X.card = j+1).card

/-- Sum of the binary program allowances for rank preparation, candidate
construction, exhaustive masks, and index tie breaking. Scheduling and
tape assembly are external to this stage allowance. -/
def stageAllowance {n : ℕ} (R : Fin n → Box ℕ) (W rankPower rowPower maskPower choicePower : ℕ) : ℕ :=
  n^rankPower +
    if n < W then 2^n*(n^maskPower+n^choicePower)
    else tableStageCount (enumerate R W) *
      (n^(rowPower*W)+(n+n^(13*W))*n^choicePower)

end Lax610153.WeightStages
