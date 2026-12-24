import Lax610153.Readings
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option

/-!
---
title: The four actual windows at a new pair
type: definition
---
Use a separate copy of the traversal relation for each version.
Each window is read by iterating to predecessor and successor edges.
Its priority name encodes exactly the entire radius 3s word, with
a provision for missing entries. Only complete windows are tested.
-/
namespace Lax610153.WindowTests
open Lax610153.Traversals Lax610153.Readings Lax610153.TimeRanges
open Lax610153.Availability Lax610153.Deletions Lax610153.Walks

variable {α : Type} [Fintype α] {s m : ℕ}
abbrev Alphabet (s : ℕ) (α : Type) [Fintype α] :=
  Fin (Fintype.card (Fin (6*s+1) → Option α))

noncomputable def number (s : ℕ) (α : Type) [Fintype α] :=
  Fintype.equivFin (Fin (6*s+1) → Option α)

def kept (E : Walks.System) (w : Tick → Fin m) (v : Fin m) (x y : Tick) :=
  E x y ∧ w (other x) ≠ v ∧ w (other y) ≠ v

def prior (F E : Walks.System) (U : Systems m) (w : Tick → Fin m) (v : Fin m) :=
  joined F (U v) (kept E w v)

def newly (E : Walks.System) (w : Tick → Fin m) (v : Fin m) (x y : Tick) :=
  kept E w v x y ∨ kept E w v y x

def readings (F E : Walks.System) (U : Systems m) (w : Tick → Fin m) (v : Fin m) :=
  jump (prior F E U w v) (newly E w v)

noncomputable def checked (s : ℕ) (R : Fin m → Edge → Edge → Prop)
    (name : Fin m → Edge → α) (ret : Fin m → Edge → Option ℤ) :
    Tests m s (Alphabet s α) where
  present v x y d := full s (R v) (oriented (x,y) d.1) (windowStart s d.2)
  word v x y d k := number s α (readWord s (R v) (name v)
    (oriented (x,y) d.1) (windowStart s d.2 + k.val))
  moving v _ x y := (ret v (x,y)).isSome
  index v _ x y := (ret v (x,y)).getD 0

noncomputable def score (s : ℕ) (σ : ℤ → α)
    (p : Equiv.Perm (Alphabet s α)) (i : ℤ) : ℝ :=
  (p (number s α (fun d => some (σ (i+d.val-3*(s:ℤ)))))).val

def safe (R : Fin m → Edge → Edge → Prop) (name : Fin m → Edge → α)
    (ret : Fin m → Edge → Option ℤ) (c : Deletions.Choice m s (Alphabet s α))
    (v : Fin m) (a : Edge) :=
  ¬marked (checked s R name ret) c v a.1 a.2 ∨ ¬marked (checked s R name ret) c v a.2 a.1

end Lax610153.WindowTests
