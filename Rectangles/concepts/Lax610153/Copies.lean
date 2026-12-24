import Lax610153.Pieces
/-!
---
title: Transport between time copies on the overlay of ports
type: definition
---
An entry identifies a group and a designated port. A transferred
copy names an old and a new entry and a physical coordinate in the
corresponding closed hull. Reading the same coordinate at both ends
gives the graph of the transfer in time coordinates.
-/

namespace Lax610153.Copies
open Lax610153.Transfer Lax610153.Schedules Lax610153.Groups
open Lax610153.Extensions Lax610153.Definitions Lax610153.Pieces

abbrev Copy := Entry × ℝ

def graphOf (Z : Set (Entry × Entry)) (H : Entry × Entry → Set ℝ)
    (old new : Entry → ℝ → ℝ) (x y : Copy) : Prop :=
  (x.1,y.1) ∈ Z ∧ ∃ t ∈ H (x.1,y.1), old x.1 t = x.2 ∧ new y.1 t = y.2

def PartialMatching {α : Type} (R : α → α → Prop) : Prop :=
  (∀ x y z, R x y → R x z → y = z) ∧ (∀ x y z, R y x → R z x → y = z)

def position (x : Copy) : Set Cell × ℝ := (x.1.1,x.2)

def Coherent (R : Copy → Copy → Prop) : Prop :=
  ∀ x y z w, R x y → R z w → position y = position w → position x = position z

structure Timed (M : Set Rod) (E : Set Stroke) (U : Set (Set Cell)) (P : Set Cell → Set Rod)
    (times : Set Cell → Stroke → ℝ) (read : Entry → ℝ → ℝ)
    (cuts : Set Cell → ℝ → Region) : Prop where
  schedule : ∀ C ∈ U, Schedule M E C (P C) (times C) (fun i => read (C,i)) (cuts C)
  pieces : ∀ C ∈ U, ∀ t, small (cuts C t)

end Lax610153.Copies
