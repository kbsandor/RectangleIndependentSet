import Lax610153.CyclicStrip

/-!
---
title: Path and cyclic strips across updates
type: definition
---
The common record supplies the geometry and the interval presentation.
The version data below have two roles. Certain pairs are protected.
Availability uses the full formal return, with a limit on the number
of steps. Positive walks already determine their initial position.
We allow the empty trace everywhere, which never affects a score.
-/
namespace Lax610153.StripFamily
open Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation Lax610153.Groups
open Lax610153.Predecessor Lax610153.Bands Lax610153.BandMaps Lax610153.ItineraryWindows
open Lax610153.Versions (Record base)
open Lax610153.CyclicStrip Lax610153.Availability Lax610153.ReturnBands Lax610153.Returns
open Lax610153.CycleRows Lax610153.PhaseCharts Lax610153.Traversals
open scoped Classical
variable {B : Cell} {A : Source B} {m s : ℕ}

structure Layer (s : ℕ) where
  path : Walks.System
  rings : Set (Cycle s)

def onRing (R : Set (Cycle s)) (x : Tick) :=
  ∃ C ∈ R, occupies C C.base x

def protectedPairs (M : Layer s) : Walks.System :=
  fun x y => M.path x y ∨ ∃ C ∈ M.rings, guard C x y

def inRing (R : Set (Cycle s)) (n : ℕ) (a : ℕ → Tick) :=
  ∃ C ∈ R, n ≤ s*C.len ∧ follows (edges C C.base) n a

def certified (M : Layer s) (x : Tick) (n : ℕ) :=
  ∃ a, a 0 = x ∧ (follows M.path n a ∨ inRing M.rings n a)

structure Rings (r : Record A m s) (R : Set (Cycle s)) : Prop where
  finite : R.Finite
  regular : ∀ C ∈ R, Regular C
  inside : ∀ C ∈ R, ∀ i < C.len, ∀ x ∈ C.base, C.row i x ∈ states r
  sub : ∀ C ∈ R, ∀ x y, edges C C.base x y → r.P x y
  apart : ∀ C ∈ R, ∀ D ∈ R, ∀ x, occupies C C.base x → occupies D D.base x → C = D

structure Ready (r : Record A m s) (M : Layer s) (z : ℕ) : Prop where
  cycles : Rings r M.rings
  paired : Paired M.path
  sub : ∀ x y, M.path x y → r.P x y
  away : ∀ x y, M.path x y → ¬onRing M.rings x
  cost : domainCost M.path z
  count : M.rings.ncard ≤ z

def valid (r : Record A m s) (M : Fin m → Layer s) (z : ℕ) :=
  (∀ v, Ready r (M v) z) ∧ invariant (base s) (fun v => certified (M v))

noncomputable def made (P : Walks.System) (I : Set Tick) (l : ℕ)
    (h : ℝ ≃o ℝ) (num : ℝ → ℤ) (r : Fin s) : Cycle s :=
  ⟨trimmed I h num r,l,fun i x => route P x i,h,num,r⟩

def created {α : Type} (P E : Walks.System) (name : Edge → α) (J : α → α)
    (positive : α → Prop) (r : Fin s) : Set (Cycle s) :=
  {C | C.base.Nonempty ∧ ∃ f p l h num, chosenRow P E name J positive s f p l h num ∧
    C = made P (bases P E name s f) l h num r}

end Lax610153.StripFamily
