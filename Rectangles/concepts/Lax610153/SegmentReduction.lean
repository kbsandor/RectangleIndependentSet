import Lax610153.SegmentBands
import Lax610153.WeightedAlgorithm

/-!
---
title: A reduction from segments to positive-area rational boxes
type: definition
---
A strictly increasing function inside each band gives boxes of positive
area for all input segments. This uses the main rectangle algorithm
and its width. The faster segment construction of Section 5 instead
uses plateaus on the independent witness.
-/
namespace Lax610153.SegmentReduction
open Lax610153.Ranking Lax610153.Definitions Lax610153.OriginalSegments
open Lax610153.SegmentBands Lax610153.WeightedAlgorithm

variable (touch : Bool) {n : ℕ} (S : Fin n → Segment)

def independent (X : Family n) : Prop :=
  (X : Set (Fin n)).PairwiseDisjoint fun i => locus touch (S i)

/-- A rational value always within one unit of the band center. -/
def coordQ (i : Fin n) (x : ℚ) : ℚ :=
  (eventRank (events touch S (!(S i).vertical)) (supportKey (S i).level) : ℚ)
    + 1 - 1 / (max 0 x + 1)

noncomputable def ordinate (v : Bool) (q : ℚ) (x : ℝ) : ℝ :=
  bandCenter touch S v q + 1 - 1 / (max 0 x + 1)

def reduceBox (i : Fin n) : Box ℚ :=
  let p := fun b => (eventRank (events touch S (S i).vertical) (endpointKey touch S i b) : ℚ)
  let along : Interval ℚ := ⟨p false,p true⟩
  let across : Interval ℚ := ⟨coordQ touch S i along.lo,coordQ touch S i along.hi⟩
  if (S i).vertical then ⟨across,along⟩ else ⟨along,across⟩

def select (ε : ℚ) (v : Fin n → ℚ) : Family n :=
  independentSet ε false (reduceBox touch S) v

end Lax610153.SegmentReduction
