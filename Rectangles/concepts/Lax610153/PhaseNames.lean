import Lax610153.ReturnBands

/-!
---
title: Oriented phases of periodic traversal words
type: definition
---
A periodic phase is a two-sided extension centered on a real
traversal. Shifts and reversed shifts belong to the same group.
Among the phases that occur centrally, choose a representative
with positive initial direction. The direction is recorded in the
letter, so every occurrence of this phase has that direction.
-/
namespace Lax610153.PhaseNames
open Lax610153.Traversals Lax610153.Readings Lax610153.Walks
open Lax610153.TimeRanges Lax610153.ReturnTests
open scoped Classical

variable {α : Type}

def roll (f : ℤ → α) (d : ℤ) : ℤ → α := fun i => f (d+i)
def mirror (J : α → α) (f : ℤ → α) : ℤ → α := fun i => J (f (-i))
def reverseList (b : ℤ → Edge) : ℤ → Edge := fun i => rev (b (-i))
def smallPeriod (s : ℕ) (f : ℤ → α) :=
  ∃ p : ℤ, 0 < p ∧ p ≤ s ∧ Function.Periodic f p

structure Least (s : ℕ) (f : ℤ → α) (p : ℕ) : Prop where
  pos : 0 < p
  bound : p ≤ s
  periodic : Function.Periodic f (p:ℤ)
  minimal : ∀ d : ℤ, 0 < d → Function.Periodic f d → (p:ℤ) ≤ d

structure Occurs (R : Edge → Edge → Prop) (name : Edge → α) (s : ℕ)
    (f : ℤ → α) (b : ℤ → Edge) : Prop where
  small : smallPeriod s f
  steps : chain R b (-(10*(s:ℤ))) (10*s)
  reads : ∀ i : ℤ, -(10*(s:ℤ)) ≤ i → i ≤ 10*s → name (b i) = f i

def group (J : α → α) (f : ℤ → α) : Set (ℤ → α) :=
  {g | (∃ t, g = roll f t) ∨ ∃ t, g = roll (mirror J f) t}

def eligiblePhase (R : Edge → Edge → Prop) (name : Edge → α) (s : ℕ)
    (positive : α → Prop) : Set (ℤ → α) :=
  {f | positive (f 0) ∧ ∃ b, Occurs R name s f b}

noncomputable def pick (A : Set (ℤ → α)) (J : α → α) (f : ℤ → α) :=
  if existsPhase : (A ∩ group J f).Nonempty then existsPhase.choose else f

def selected (A : Set (ℤ → α)) (J : α → α) (f : ℤ → α) :=
  f ∈ A ∧ pick A J f = f

/-- A point on a directed row between new traversals. Index i
counts new traversals and d counts old steps since the last one. -/
def onRow (P E : Walks.System) (b : ℤ → Edge) (i d : ℕ) (x : Tick) :=
  journey (old P E) d (afterEdge (b i)) x ∧
    ∃ l, journey (old P E) l x (b ((i:ℤ)+1)).1

end Lax610153.PhaseNames
