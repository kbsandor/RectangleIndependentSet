import Lax610153.Paths
import Lax610153.Versions

/-!
---
title: Time intervals on one outgoing copy
type: definition
---
A band is an interval on a single panel and copy. It can include
both, either or neither endpoint. The time coordinate orders its
points. Families need cover only the states of interest.
-/
namespace Lax610153.Bands
open Lax610153.TimeRanges Lax610153.Orientation Lax610153.Walks Lax610153.Groups
open Lax610153.Paths Lax610153.Predecessor Lax610153.Versions

def time (x : Tick) := x.1.2
def atTime (x : Tick) (t : ℝ) : Tick := ((x.1.1,t),x.2)
def states {B : Cell} {A : Source B} {m s : ℕ} (r : Record A m s) :=
  {x : Tick | x.1.1 ∈ A.U ∧ time x ∈ Set.Icc (r.R.lo x.1.1) (r.R.hi x.1.1)}

structure Band (I : Set Tick) : Prop where
  nonempty : I.Nonempty
  fixed : ∀ x ∈ I, ∀ y ∈ I, sameCopy x y
  between : ∀ x ∈ I, ∀ y ∈ I, ∀ z, sameCopy x z → time x ≤ time z → time z ≤ time y → z ∈ I

structure Pieces (F : Set (Set Tick)) : Prop where
  finite : F.Finite
  band : ∀ I ∈ F, Band I
  apart : F.PairwiseDisjoint id

structure Split (D : Set Tick) (F : Set (Set Tick))  : Prop extends Pieces F where
  union : ⋃₀ F = D

structure Charts (D : Set Tick) (P : Walks.System) (F : Set (Set Tick))  : Prop extends Split D F where
  start : ∀ I ∈ F, ∀ x ∈ I, ∀ y ∈ I, stop P (other x) ↔ stop P (other y)
  status : ∀ I ∈ F, ∀ x ∈ I, ∀ y ∈ I, stop P x ↔ stop P y
  arrive : ∀ I ∈ F, ∀ x ∈ I, ∀ y ∈ I, ∀ u v, P x u → P y v → sameCopy u v
  stays : ∀ x y, P x y → x ∈ D
  flip : ∀ x ∈ D, other x ∈ D

def overlap (F G : Set (Set Tick)) :=
  {K : Set Tick | K.Nonempty ∧ ∃ I ∈ F, ∃ J ∈ G, K = I ∩ J}

def constantOn (F : Set (Set Tick)) (a b : Tick) := ∃ I ∈ F, a ∈ I ∧ b ∈ I

end Lax610153.Bands
