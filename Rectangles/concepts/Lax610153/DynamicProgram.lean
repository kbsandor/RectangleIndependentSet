import Lax610153.Definitions
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Pairwise
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.Lex
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
---
title: Dynamic programming on sets
type: definition
---
A description contributes its contained set and its number of sides.
The cost of a state is the least such number. A transition uses a
nonempty family of compatible proper subsets with total cost at most
$W$. Single children and omitted objects are allowed. The answer stores
the selected indices, so its weight gives the value of the recurrence.
-/

namespace Lax610153.DynamicProgram
open Lax610153.Definitions Lax263307.WeightedIndependentSet

abbrev Descriptions (n : ℕ) := Finset (Family n × ℕ)

variable {n : ℕ} (D : Descriptions n) (W : ℕ) (G : SimpleGraph (Fin n))
  [DecidableRel G.Adj] (w : Fin n → ℚ)

def states : Finset (Family n) := (D.image Prod.fst).filter (· ≠ ∅)

def costs (X : Family n) : Finset ℕ := (D.filter (fun p => p.1 = X)).image Prod.snd

def cost (X : Family n) : ℕ :=
  if h : (costs D X).Nonempty then (costs D X).min' h else 0

def Compatible (X Y : Family n) : Prop :=
  Disjoint X Y ∧ ∀ i ∈ X, ∀ j ∈ Y, ¬ G.Adj i j

instance : DecidableRel (Compatible G) := by
  intro X Y
  unfold Compatible
  infer_instance

def Admissible (X : Family n) (C : Finset (Family n)) : Prop :=
  C.Nonempty ∧ (∀ Y ∈ C, Y ⊂ X) ∧ (C : Set (Family n)).Pairwise (Compatible G) ∧
  (∑ Y ∈ C, cost D Y) ≤ W

instance (X : Family n) : DecidablePred (Admissible D W G X) := by
  intro C
  unfold Admissible
  infer_instance

def transitions (X : Family n) : Finset (Finset (Family n)) :=
  (states D).powerset.filter (Admissible D W G X)

/-- Use the sorted indices to break ties deterministically. -/
def key (S : Family n) : ℚ ×ₗ List (Fin n) := toLex (weight w S, S.sort (· ≤ ·))

def best (F : Finset (Family n)) : Family n :=
  if h : F.Nonempty then (ofLex ((F.image (key w)).max' (h.image _))).2.toFinset else ∅

def choices (X : Family n) (previous : Family n → Family n) : Finset (Family n) :=
  X.image (fun i => {i}) ∪ (transitions D W G X).image (fun C => C.biUnion previous)

/-- Strong induction calls the recurrence only on smaller sets. -/
def solve : Family n → Family n :=
  Finset.strongInduction (p := fun _ => Family n) fun X recAns =>
    best w (choices D W G X (fun Y => if h : Y ⊂ X then recAns Y h else ∅))

def exhaustive : Family n :=
  best w (Finset.univ.powerset.filter fun S : Family n => G.IsIndepSet S)

def answer : Family n :=
  if n < W then exhaustive G w else solve D W G w Finset.univ

end Lax610153.DynamicProgram
