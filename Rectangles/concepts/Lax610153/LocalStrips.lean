import Lax610153.StripBounds
import Lax610153.CodedLevels

/-!
---
title: The formal pairing after the marker deletion
type: definition
---
Keep a formal matching after the marker test. Block boundaries can
still remove actual teeth. The path case below excludes repetitions
of the same radius 3s word and arrival copy. It is a special case,
not a condition inferred from the manuscript.
-/
namespace Lax610153.LocalStrips
open Lax610153.Groups Lax610153.Bands Lax610153.Walks Lax610153.Availability
open Lax610153.TimeRanges Lax610153.Deletions Lax610153.WindowTests
open Lax610153.ReturnTests Lax610153.StripPolicy Lax610153.StripBounds
open Lax610153.Traversals Lax610153.Versions Lax610153.Predecessor

variable {m s N k : ℕ} {B : Cell} {T : Source B} {α : Type} [LinearOrder α]

def unmarked (E : Walks.System) (D : Tests m s α) (c : Deletions.Choice m s α)
    (v : Fin m) : Walks.System :=
  fun x y => E x y ∧ ¬marked D c v x y

def formal (F E : Walks.System) (U : Systems m) (w : Tick → Fin m)
    (D : Tests m s α) (c : Deletions.Choice m s α) (v : Fin m) : Walks.System :=
  fun x y => moved F (U v) x y ∨ unmarked (newly E w v) D c v x y

def noRepeat {β : Type} (P E : Walks.System) (s : ℕ) (name : Edge → β) :=
  ∀ y n x, ¬repetition P E s name y n x

noncomputable def markerSize (r : Record T m s) (k a b : ℕ) :=
  a + 2 * (chartSize r b + markSize r k (a+b) b)

def nonperiodic (u : Record T m s) (F E : Walks.System) (U : Systems m)
    (w : Tick → Fin m) (N k : ℕ) :=
  ∀ v, noRepeat (prior F E U w v) (newly E w v) s
    (letters N k (states u) u.P F E U w v)

end Lax610153.LocalStrips
