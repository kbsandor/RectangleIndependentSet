import Lax610153.CycleOutput
import Lax610153.PositionTests

/-!
---
title: Cyclic strips with a persistent parameter
type: definition
---
Keep the original time parameter for a cycle. Each transported row
has its own monotone clock. A formal return can cross a block boundary.
The pairs protected through the next transfer stay within a block.
-/
namespace Lax610153.CyclicStrip
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation
open Lax610153.Bands Lax610153.ItineraryWindows Lax610153.Returns
open scoped Classical

structure Cycle (s : ℕ) where
  base : Set Tick
  len : ℕ
  row : ℕ → Tick → Tick
  h : ℝ ≃o ℝ
  num : ℝ → ℤ
  shift : Fin s

variable {s : ℕ}

def advance (C : Cycle s) (x : Tick) (i : ℕ) (y : Tick) (j : ℕ) :=
  (i+1 < C.len ∧ y = x ∧ j = i+1) ∨
    (i+1 = C.len ∧ time y = C.h (time x) ∧ j = 0)

def arc (C : Cycle s) (D : Set Tick) (a b : Tick) :=
  ∃ x ∈ D, ∃ i < C.len, ∃ y ∈ D, ∃ j < C.len,
    advance C x i y j ∧ C.row i x = a ∧ other (C.row j y) = b

def edges (C : Cycle s) (D : Set Tick) : Walks.System :=
  fun a b => arc C D a b ∨ arc C D b a

def part (C : Cycle s) (W : Set ℝ) := C.base ∩ time ⁻¹' W

def guard (C : Cycle s) : Walks.System :=
  fun a b => ∃ z ∈ time '' C.base, edges C (part C (block C.h C.num s C.shift z)) a b

def occupies (C : Cycle s) (D : Set Tick) (a : Tick) :=
  ∃ x ∈ D, ∃ i < C.len, (C.row i x).1 = a.1

def wholePart (C : Cycle s) (W : Set ℝ) :=
  W.Nonempty ∧ W.OrdConnected ∧ W ⊆ time '' C.base ∧
    ∀ z ∈ W, block C.h C.num s C.shift z ⊆ W

structure Regular (C : Cycle s) : Prop where
  band : Band C.base
  positive : 0 < C.len
  maps : ∀ i < C.len, LocalMap C.base (C.row i)
  unique : ∀ i < C.len, ∀ j < C.len, ∀ x ∈ C.base, ∀ y ∈ C.base,
    (C.row i x).1 = (C.row j y).1 → i = j ∧ x = y
  numbering : Numbering C.h C.num
  blocks : ∀ z ∈ time '' C.base, block C.h C.num s C.shift z ⊆ time '' C.base

noncomputable def transport (C : Cycle s) (W : Set ℝ) (F : Walks.System) : Cycle s :=
  { C with base := part C W, row := fun i x => mate F (C.row i x) }

def intact (C : Cycle s) (W : Set ℝ) (F : Walks.System) :=
  ∀ i < C.len, ∀ x ∈ part C W, PositionTests.together F (C.row i x).1

def carries (C : Cycle s) (W : Set ℝ) (F : Walks.System) :=
  ∀ i < C.len, ∀ x ∈ part C W, F (C.row i x) (mate F (C.row i x)) ∧
    F (other (C.row i x)) (other (mate F (C.row i x)))

end Lax610153.CyclicStrip
