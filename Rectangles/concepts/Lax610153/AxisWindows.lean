import Lax610153.Shells

/-!
---
title: Consecutive shells on a line
type: definition
---
The order key is the coordinate along the line. The functions lo and hi
give the interval of lines meeting a shell. At a side coordinate we
distinguish the list on the line from the list just after it.
-/
noncomputable section
namespace Lax610153.AxisWindows
open Lax610153.Definitions

variable {n : ℕ}

def consecutive (A : Family n) (key : Fin n → ℝ) (W : Family n) : Prop :=
  W ⊆ A ∧ ∀ i ∈ W, ∀ j ∈ W, ∀ k ∈ A, key i ≤ key k → key k ≤ key j → k ∈ W

def straddles (key : Fin n → ℝ) (W : Family n) (k : Fin n) : Prop :=
  ∃ i ∈ W, ∃ j ∈ W, key i ≤ key k ∧ key k ≤ key j

def earlier (key : Fin n → ℝ) (W : Family n) (k : Fin n) : ℕ :=
  (W.filter fun i => key i < key k).card

def active (V : Family n) (lo hi : Fin n → ℝ) (x : ℝ) (after : Bool) : Family n :=
  V.filter fun i => lo i ≤ x ∧ if after then x < hi i else x ≤ hi i

def window (V : Family n) (key lo hi : Fin n → ℝ) (t : ℕ) (W : Family n) :=
  W.card = t ∧ ∃ x, consecutive (active V lo hi x false) key W

def windows (V : Family n) (key lo hi : Fin n → ℝ) (t : ℕ) : Finset (Family n) :=
  open scoped Classical in
  V.powerset.filter (window V key lo hi t)

end Lax610153.AxisWindows
