import Lax610153.Availability

/-!
---
title: Complete paths of outgoing copies
type: definition
---
A complete path starts and ends at stops. A spelling records the
panel and outgoing index of each state. Reversal exchanges the two
copies at each position, including the stops.
-/
namespace Lax610153.Paths
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation

def stop (P : Walks.System) (x : Tick) := ∀ y, ¬P x y

def complete (P : Walks.System) (n : ℕ) (a : ℕ → Tick) :=
  follows P n a ∧ stop P (other (a 0)) ∧ stop P (a n)

def flipPath (n : ℕ) (a : ℕ → Tick) (i : ℕ) := other (a (n-i))

def spelling (n : ℕ) (a : ℕ → Tick) : Fin (n+1) → Set Cell × Bool :=
  fun i => ((a i.val).1.1,(a i.val).2)

def short (P : Walks.System) (k : ℕ) := ∀ n a, follows P n a → n ≤ k

end Lax610153.Paths
