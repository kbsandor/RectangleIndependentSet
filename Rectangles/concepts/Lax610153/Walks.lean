import Lax610153.Update

/-!
---
title: Projecting walks of transferred pairings
type: definition
---
A state records an outgoing copy. The arriving copy at the end of
a step is the other copy of the next state. Only the arriving copy
at the very end needs a preimage. The walk can stop at a dummy.
-/
namespace Lax610153.Walks
open Lax610153.Groups Lax610153.Transfer Lax610153.Copies Lax610153.TimeRanges
open Lax610153.Predecessor Lax610153.Subdivision Lax610153.Refinement

abbrev System := Tick → Tick → Prop

def other (x : Tick) : Tick := (x.1,!x.2)

structure Paired (P : System) : Prop where
  reverse : ∀ x y, P x y → P y x
  matching : PartialMatching P
  different : ∀ x, ¬P x x

def journey (P : System) : ℕ → Tick → Tick → Prop
  | 0, x, y => x = y
  | n + 1, x, y => ∃ z, P x (other z) ∧ journey P n z y

def moved (F P : System) (a b : Tick) : Prop :=
  ∃ x y, F x a ∧ F y b ∧ P x y

def joined (F P E : System) (a b : Tick) : Prop :=
  moved F P a b ∨ E a b ∨ E b a

variable {B : Cell} {A : Source B} {N : Layout B}

noncomputable def change (G : Children.Family A N) (J : Entry × Entry → Set ℝ)
    (R V : Ranges) : System :=
  encode R V (graphOf (links G) J (priorReading A) G.clockAt)

noncomputable def fresh (G : Children.Family A N) (H : Entry → Set ℝ)
    (L : Entry × Entry → Set ℝ) (V : Ranges) : System :=
  encode V V (graphOf (meetings G H) L G.clockAt G.clockAt)

structure Projects (F : System) : Prop where
  walks : ∀ (P : System) (n : ℕ) (a b : Tick), journey (moved F P) (n+1) a b →
    ∃! e : Tick × Tick, F e.1 a ∧ F (other e.2) (other b) ∧ journey P (n+1) e.1 e.2

end Lax610153.Walks
