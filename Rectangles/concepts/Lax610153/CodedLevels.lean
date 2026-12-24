import Lax610153.StripPolicy

/-!
---
title: A schedule with actual traversal words
type: definition
---
The common system of every level has a finite chart. The same palette
works for every version and every level on a fixed finite schedule.
At each nonempty step the priority and shift tests are computed
from the pre-deletion matching, including its interpolated pairs.
-/
namespace Lax610153.CodedLevels
open Lax610153.Groups Lax610153.Spines Lax610153.Combs Lax610153.Predecessor
open Lax610153.Bands Lax610153.StripPolicy Lax610153.Levels
open Lax610153.WindowTests Lax610153.Readings Lax610153.Traversals
open Lax610153.TimeRanges Lax610153.Walks Lax610153.Availability Lax610153.Words

variable {ι : Type} {S : ι → Segment} {B : Cell} {m s : ℕ}

def painted (N : ℕ) (t : Level S B m s) :=
  96 * t.book.D.ncard + 6 * t.A.U.ncard ≤ N ∧
  Colors (states t.book) t.book.P N (paint (states t.book) t.book.P N)

inductive Coded [DecidableEq ι] (g : Rules ι) (N k : ℕ) :
    Level S B m s → List ℕ → Level S B m s → ℕ → Prop
  | nil (t) : Coded g N k t [] t 0
  | cons {h t u d ds cost} : Advance g (policyFor N k) h d t → painted N t →
      Coded g N k t ds u cost → Coded g N k h (d :: ds) u (t.A.M.ncard + cost)

def central {α : Type} (s : ℕ) (name : Edge → α) (b : ℕ → Edge) (L : ℕ) :=
  ∀ t : ℕ, 14*s ≤ t → t + 14*s < L →
    ∃ q : ℤ, 0 < q ∧ q ≤ s ∧
      HasPeriod (fun j : ℤ => name (b ((t : ℤ) + j).toNat)) (10*(s:ℤ)) q

open scoped Classical

def reads {α : Type} (s : ℕ) (P E : Walks.System) (R : Edge → Edge → Prop)
    (name : Edge → α) : Prop :=
  ∀ n a, Lax610153.Orientation.follows P n a →
    let V := (Finset.range n).filter (newAt E a)
    ∃ b : ℕ → Edge, central s name b V.card ∧
      (∀ i, i+1 < V.card → R (b i) (b (i+1))) ∧
      ∃ idx : ℕ → ℕ, (∀ i < V.card, idx i ∈ V) ∧
        (∀ i j, i < j → j < V.card → idx i < idx j) ∧
        (∀ j ∈ V, ∃ i < V.card, idx i = j) ∧
        ∀ i < V.card, b i = (a (idx i),other (a (idx i + 1)))

end Lax610153.CodedLevels
