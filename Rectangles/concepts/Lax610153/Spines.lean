import Lax610153.Definitions
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Connected.Basic

/-!
---
title: Free segments and admissible spines
type: definition
---
Use the direction of the test segment as the first coordinate. Thus the
test runs from (a,c) to (b,c). Exchanging the two axes handles a vertical
test. A free segment is closed. Crossing requires the relative interiors
on both sides. A test may touch old combs at its endpoints, while a new
spine must avoid them everywhere. Extra forbidden coordinates can include
any finite data from prior stages.
-/

namespace Lax610153.Spines
open Lax610153.Definitions Lax610153.Ranking

structure Segment where
  vertical : Bool
  lo : ℝ
  hi : ℝ
  level : ℝ
  length_pos : lo < hi

def turn (s : Segment) : Segment := { s with vertical := !s.vertical }

def trace (a b c : ℝ) : Region := Set.Icc a b ×ˢ {c}

def points (s : Segment) : Region :=
  if s.vertical then {s.level} ×ˢ Set.Icc s.lo s.hi else trace s.lo s.hi s.level

/-- Projections of both endpoints onto the second axis. -/
def heights (s : Segment) : Set ℝ :=
  if s.vertical then {s.lo, s.hi} else {s.level}

def openBox (B : Box ℝ) : Region :=
  Set.Ioo B.x.lo B.x.hi ×ˢ Set.Ioo B.y.lo B.y.hi

def Clear (O : Region) (a b c : ℝ) : Prop :=
  ∀ x ∈ Set.Ioo a b, (x, c) ∉ O

def Meets (s : Segment) (a b c : ℝ) : Prop :=
  ∃ x ∈ Set.Icc a b, (x, c) ∈ points s

def Crosses (s : Segment) (a b c : ℝ) : Prop :=
  s.vertical = true ∧ s.level ∈ Set.Ioo a b ∧ c ∈ Set.Ioo s.lo s.hi

variable {ι : Type}

noncomputable def hits (S : ι → Segment) (A : Finset ι) (a b c : ℝ) : Finset ι := by
  classical
  exact A.filter fun i => Meets (S i) a b c

noncomputable def crossings (S : ι → Segment) (A : Finset ι) (a b c : ℝ) : Finset ι := by
  classical
  exact A.filter fun i => Crosses (S i) a b c

def levels (S : ι → Segment) (A : Finset ι) : Set ℝ := ⋃ i ∈ A, heights (S i)

structure Free (S : ι → Segment) (A : Finset ι) (B : Box ℝ) : Prop where
  inside : ∀ i ∈ A, points (S i) ⊆ openBox B
  separate : (A : Set ι).PairwiseDisjoint fun i => points (S i)
  distinctY : (A : Set ι).PairwiseDisjoint fun i => heights (S i)
  distinctX : (A : Set ι).PairwiseDisjoint fun i => heights (turn (S i))

def Away (S : ι → Segment) (A : Finset ι) (O : Region) : Prop :=
  ∀ i ∈ A, Disjoint (points (S i)) O

/-- The clearance tolerance bounds how far the endpoints extend past
the outermost crossings. There is no prescribed minimum clearance. -/
structure Choice where
  xs : Finset ℝ
  ys : Finset ℝ
  tol : ℝ
  pos : 0 < tol

structure Admissible (S : ι → Segment) (A : Finset ι) (B : Box ℝ) (O : Region)
    (G : Choice) (l r y : ℝ) : Prop where
  length_pos : l < r
  inside : trace l r y ⊆ openBox B
  avoids : Disjoint (trace l r y) O
  support : y ∉ (G.ys : Set ℝ) ∪ levels S A
  left : l ∉ (G.xs : Set ℝ) ∪ levels (turn ∘ S) A
  right : r ∉ (G.xs : Set ℝ) ∪ levels (turn ∘ S) A
  transverse : hits S A l r y = crossings S A l r y
  nearLeft : ∃ i ∈ crossings S A l r y, (S i).level < l + G.tol
  nearRight : ∃ i ∈ crossings S A l r y, r < (S i).level + G.tol

/-- One direction of the stopping condition after threshold d. -/
def Saturated (S : ι → Segment) (A : Finset ι) (B : Box ℝ) (O : Region)
    (G : Choice) (d : ℕ) : Prop :=
  ∀ l r y, Admissible S A B O G l r y → (crossings S A l r y).card < d

def AtMostComponents (Z : Region) (k : ℕ) : Prop :=
  ∃ C : Finset Region, C.card ≤ k ∧ ∀ p ∈ Z, connectedComponentIn Z p ∈ C

def addComb (S : ι → Segment) (H : Finset ι) (O : Region) (l r y : ℝ) : Region :=
  O ∪ trace l r y ∪ ⋃ i ∈ H, points (S i)

end Lax610153.Spines
