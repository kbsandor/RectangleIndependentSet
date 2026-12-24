import Lax610153.Paths

/-!
---
title: New traversals and the intervening old steps
type: definition
---
The starting and arriving copies of a new traversal form an ordered
pair. To reach the next traversal leave through the other copy and
take only old steps up to the next departing copy.
-/
namespace Lax610153.Traversals
open Lax610153.TimeRanges Lax610153.Walks

abbrev Edge := Tick × Tick
def rev (a : Edge) : Edge := (a.2,a.1)
def old (P E : Walks.System) : Walks.System := fun x y => P x y ∧ ¬E x y

def jump (P E : Walks.System) (a b : Edge) :=
  E a.1 a.2 ∧ E b.1 b.2 ∧ ∃ k, journey (old P E) k (other a.2) b.1

end Lax610153.Traversals
