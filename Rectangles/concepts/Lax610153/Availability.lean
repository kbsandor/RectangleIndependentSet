import Lax610153.Orientation

/-!
---
title: Available walks and omission at a new pair
type: definition
---
A version records which walks are available by starting outgoing
copy and length. The local tests below are the ones used in the
induction. Proving that the strip construction meets them requires
separate geometric and combinatorial arguments.
-/
namespace Lax610153.Availability
open Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation
open scoped Classical

abbrev Systems (m : ℕ) := Fin m → Walks.System
abbrev ListOfWalks (m : ℕ) := Fin m → Tick → ℕ → Prop
abbrev Scores (m : ℕ) := Fin m → Tick → ℕ

variable {m : ℕ}

def invariant (b : ℕ) (X : ListOfWalks m) : Prop :=
  ∀ (a : Tick) (n : ℕ) (W : Finset (Fin m)), W.Nonempty →
    (∀ v ∈ W, X v a n) → n < b ^ (m - W.card)

/-- In a surviving old path all prefixes project. The test also checks
that these steps actually exist after restricting and moving the pairs. -/
def possible (F : Walks.System) (U : Systems m) (X : ListOfWalks m)
    (v : Fin m) (a : Tick) (n : ℕ) : Prop :=
  ∀ k, 0 < k → k ≤ n → (∃ y, journey (moved F (U v)) k a y) ∧
    ∃ x, F x a ∧ X v x k

structure Lengths (F : Walks.System) (U : Systems m) (X : ListOfWalks m)
    (p : Scores m) (winner : Tick → Fin m) : Prop where
  exact : ∀ v a n, n ≤ p v a ↔ possible F U X v a n
  best : ∀ v a, p v a ≤ p (winner a) a

def newAt (E : Walks.System) (a : ℕ → Tick) (i : ℕ) : Prop :=
  E (a i) (other (a (i+1))) ∨ E (other (a (i+1))) (a i)

def tests (b : ℕ) (E : Walks.System) (p : Scores m) (v : Fin m)
    (a : ℕ → Tick) (n : ℕ) : Prop :=
  ((Finset.range n).filter (newAt E a)).card < b ∧
  ∀ l r : ℕ, l ≤ r → r ≤ n → (∀ i, l ≤ i → i < r → ¬newAt E a i) →
    r-l ≤ p v (a l) ∧ r-l ≤ p v (other (a r))

def admitted (b : ℕ) (E : Walks.System) (p : Scores m)
    (U : Systems m) : ListOfWalks m :=
  fun v x n => ∃ a, a 0 = x ∧ follows (U v) n a ∧ tests b E p v a n

def excludes (E : Walks.System) (winner : Tick → Fin m) (U : Systems m) : Prop :=
  ∀ v a b, U v a b → (E a b ∨ E b a) → winner (other a) ≠ v ∧ winner (other b) ≠ v

end Lax610153.Availability
