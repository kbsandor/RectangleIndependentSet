import Lax610153.Spines

/-!
---
title: Rectilinear walks and their link sets
type: definition
---
A walk has n links and n+1 vertices. The unused values of the
vertex function make taking prefixes and suffixes convenient.
A zero length link is allowed in a walk before simplifying it.
-/
noncomputable section
namespace Lax610153.LinkChains
open Lax610153.Definitions

def aligned (a b : Point) := a.1 = b.1 ∨ a.2 = b.2

def axisChain (P : Region) (n : ℕ) (x : ℕ → Point) :=
  ∀ i < n, aligned (x i) (x (i+1)) ∧ Set.uIcc (x i) (x (i+1)) ⊆ P

def simpleChain (n : ℕ) (x : ℕ → Point) :=
  (∀ i < n, x i ≠ x (i+1)) ∧
  ∀ i j, i < j → j < n → ∀ p ∈ Set.uIcc (x i) (x (i+1)),
    p ∈ Set.uIcc (x j) (x (j+1)) → j = i+1 ∧ p = x j

def trace (n : ℕ) (x : ℕ → Point) : Region :=
  {p | ∃ i < n, p ∈ Set.uIcc (x i) (x (i+1))}

def reaches (P : Region) (m : ℕ) (a b : Point) :=
  ∃ n ≤ m, ∃ x, axisChain P n x ∧ x 0 = a ∧ x n = b

end Lax610153.LinkChains
