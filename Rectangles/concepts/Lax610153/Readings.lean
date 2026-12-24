import Lax610153.ItineraryWindows
import Lax610153.Words

/-!
---
title: Reading words on the actual new traversals
type: definition
---
A directed symbol records both ends of the new edge. At each end
read the old itinerary in the opposite copy. Positive and negative
offsets in a word follow the partial bijection to the next and
previous new traversal. Missing entries are retained as none.
-/
namespace Lax610153.Readings
open Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation
open Lax610153.Paths Lax610153.Bands Lax610153.ItineraryWindows Lax610153.Traversals
open scoped Classical

variable {α : Type}

abbrev Side (k : ℕ) (α : Type) := α × (Fin (k+1) → α)
abbrev Symbol (k : ℕ) (α : Type) := Side k α × Side k α

noncomputable def side (P : Walks.System) (name : Tick → α) (k : ℕ) (x : Tick) : Side k α :=
  (name x,fun i => name (route P (other x) i.val))

noncomputable def symbol (P : Walks.System) (name : Tick → α) (k : ℕ) (a : Edge) : Symbol k α :=
  (side P name k a.1,side P name k a.2)

noncomputable def hop (R : Edge → Edge → Prop) (a : Option Edge) : Option Edge :=
  a.bind fun x => if h : ∃ y, R x y then some h.choose else none

noncomputable def offset (R : Edge → Edge → Prop) (a : Edge) (i : ℤ) : Option Edge :=
  if 0 ≤ i then (hop R)^[i.toNat] (some a)
  else (hop (Function.swap R))^[(-i).toNat] (some a)

def chain (R : Edge → Edge → Prop) (a : ℤ → Edge) (l u : ℤ) :=
  ∀ i : ℤ, l ≤ i → i < u → R (a i) (a (i+1))

noncomputable def readWord (s : ℕ) (R : Edge → Edge → Prop) (name : Edge → α)
    (a : Edge) (t : ℤ) : Fin (6*s+1) → Option α :=
  fun i => (offset R a (t + (i.val : ℤ) - 3*s)).map name

def full (s : ℕ) (R : Edge → Edge → Prop) (a : Edge) (t : ℤ) : Prop :=
  ∀ i ∈ Set.Icc (t - 3*s) (t + 4*s), ∃ x, offset R a i = some x

def windowStart (s : ℕ) (late : Bool) : ℤ := if late then -(s : ℤ) else 0
def oriented (e : Edge) (d : Bool) := if d then rev e else e

noncomputable def cutName (G : Set (Set Tick)) (x : Tick) : Option (↥G) :=
  if h : ∃ I : ↥G, x ∈ I.val then some h.choose else none

end Lax610153.Readings
