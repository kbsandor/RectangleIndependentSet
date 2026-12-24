import Lax610153.Spines
import Mathlib.Logic.Relation

/-!
---
title: Comb insertion and stopping
type: definition
---
A state consists of the remaining indices and the union of the closed
combs. The forbidden coordinates and endpoint tolerance can depend on the
state and direction. The vertical rule is expressed in exchanged axes.
A stage stops exactly when neither direction admits another insertion.
-/

namespace Lax610153.Combs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines

variable {ι : Type}

structure State (ι : Type) where
  free : Finset ι
  combs : Region

def flipBox (B : Box ℝ) : Box ℝ := ⟨B.y, B.x⟩

def flipState (q : State ι) : State ι := ⟨q.free, Prod.swap ⁻¹' q.combs⟩

structure Valid (S : ι → Segment) (B : Box ℝ) (q : State ι) : Prop where
  input : Free S q.free B
  closed : IsClosed q.combs
  away : Away S q.free q.combs

/-- Relative interior of a positive-length segment in the original plane. -/
def middle (s : Segment) : Region :=
  if s.vertical then {s.level} ×ˢ Set.Ioo s.lo s.hi else Set.Ioo s.lo s.hi ×ˢ {s.level}

noncomputable def contacts (S : ι → Segment) (A : Finset ι) (s : Segment) : Finset ι := by
  classical
  exact A.filter fun i => ∃ p ∈ points s, p ∈ points (S i)

variable [DecidableEq ι]

noncomputable def insertComb (S : ι → Segment) (q : State ι) (l r y : ℝ) : State ι :=
  let H := crossings S q.free l r y
  ⟨q.free \ H, addComb S H q.combs l r y⟩

def Draw (S : ι → Segment) (B : Box ℝ) (G : Choice) (d : ℕ) (q q' : State ι) : Prop :=
  ∃ l r y, Admissible S q.free B q.combs G l r y ∧
    d ≤ (crossings S q.free l r y).card ∧ q' = insertComb S q l r y

abbrev Rules (ι : Type) := State ι → Bool → Choice

def Step (S : ι → Segment) (B : Box ℝ) (g : Rules ι) (d : ℕ) (q q' : State ι) : Prop :=
  Draw S B (g q false) d q q' ∨
    Draw (turn ∘ S) (flipBox B) (g q true) d (flipState q) (flipState q')

def Stopped (S : ι → Segment) (B : Box ℝ) (g : Rules ι) (d : ℕ) (q : State ι) : Prop :=
  ∀ q', ¬Step S B g d q q'

end Lax610153.Combs
