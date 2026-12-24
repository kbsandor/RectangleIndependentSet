import Lax610153.Intervals

/-!
---
title: Orientations of outgoing copies and returns
type: definition
---
On a vertical spine the right-hand panel traverses the spine downwards
in counterclockwise boundary order. On a horizontal spine the upper
panel traverses the spine to the right. Combine that order with the
clock at the port to give the sign used by a walk.
-/
namespace Lax610153.Orientation
open Lax610153.Groups Lax610153.Extensions Lax610153.Patterns Lax610153.Transfer
open Lax610153.Slices Lax610153.TimeRanges Lax610153.Predecessor Lax610153.Walks

def rising (m : Motion) (i : Rod) : Bool :=
  match m with
  | .flat .. => true
  | .bent _ a _ _ _ => sign a (!i.bar.vertical)

def ccw (v side : Bool) : Bool := v ^^ side

noncomputable def sense (m : Motion) (e : Entry) : Bool :=
  (rising m e.2 == ccw e.2.bar.vertical (physical e).2)

def before (d : Bool) (x y : ℝ) := if d then x < y else y < x

def sameCopy (x y : Tick) := x.1.1 = y.1.1 ∧ x.2 = y.2

def follows (P : Walks.System) (n : ℕ) (a : ℕ → Tick) : Prop :=
  ∀ i < n, P (a i) (other (a (i+1)))

def increasingReturns (P : Walks.System) : Prop :=
  ∀ (n : ℕ) (a b : ℕ → Tick), follows P n a → follows P n b →
    (∀ i ≤ n, sameCopy (a i) (b i)) → sameCopy (a 0) (a n) →
    ((a 0).1.2 < (b 0).1.2 ↔ (a n).1.2 < (b n).1.2)

end Lax610153.Orientation
