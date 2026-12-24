import Lax610153.Availability

/-!
---
title: Deletions on new pairs in each version
type: definition
---
An ordered new pair has a positive and a negative end. Decisions
are shared by the two directions of traversal. The tests may be
specified on the entire interpolated relation. The charge counts
only the new teeth with two actual events.
-/
namespace Lax610153.Deletions
open Lax610153.TimeRanges Lax610153.Walks Lax610153.Availability
open Lax610153.Extensions Lax610153.Predecessor Lax610153.Required Lax610153.Groups
open scoped Classical

variable {m s : ℕ} {α : Type} [LinearOrder α]

/-- Tests supplied by word windows and blocks of a return. The latter
may depend on the priorities chosen in the former. -/
structure Tests (m s : ℕ) (α : Type) where
  present : Fin m → Tick → Tick → Bool × Bool → Prop
  word : Fin m → Tick → Tick → Bool × Bool → Fin (s+1) → α
  moving : Fin m → Equiv.Perm α → Tick → Tick → Prop
  index : Fin m → Equiv.Perm α → Tick → Tick → ℤ

structure Choice (m s : ℕ) (α : Type) where
  priority : Fin m → Equiv.Perm α
  shift : Fin m → Fin s

def marked (D : Tests m s α) (c : Choice m s α) (v : Fin m) (x y : Tick) : Prop :=
  ∃ d : Bool × Bool, (D.present v x y d ∧ Function.Injective (D.word v x y d)) ∧
    ∀ k, c.priority v (D.word v x y d (if d.2 then Fin.last s else 0)) ≤
      c.priority v (D.word v x y d k)

def crossing (D : Tests m s α) (c : Choice m s α) (v : Fin m) (x y : Tick) : Prop :=
  D.moving v (c.priority v) x y ∧
    (D.index v (c.priority v) x y - ((c.shift v).val : ℤ)) / (s : ℤ) ≠
    (D.index v (c.priority v) x y + 1 - ((c.shift v).val : ℤ)) / (s : ℤ)

def accept (winner : Tick → Fin m) (D : Tests m s α) (c : Choice m s α)
    (v : Fin m) (x y : Tick) : Prop :=
  winner (other x) ≠ v ∧ winner (other y) ≠ v ∧ ¬marked D c v x y ∧ ¬crossing D c v x y

def inserted (F E : Walks.System) (U : Systems m) (winner : Tick → Fin m)
    (D : Tests m s α) (c : Choice m s α) : Systems m :=
  fun v => joined F (U v) (fun x y => E x y ∧ accept winner D c v x y)

def eligible {B : Cell} (A T : Source B) : Set Rod :=
  {j ∈ T.D \ T.M | j ∉ A.D ∧ j ∉ discarded T}

def losses {B : Cell} (A T : Source B) (V : Ranges) (U : Systems m) (v : Fin m) :=
  {j ∈ eligible A T | ¬represented T V (U v) j}

end Lax610153.Deletions
