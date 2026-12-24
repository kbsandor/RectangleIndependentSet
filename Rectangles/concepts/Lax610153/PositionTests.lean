import Lax610153.Versions

/-!
---
title: Testing copies on an old panel
type: definition
---
A test asks which link carries a copy and whether both copies travel
to a common position. The latter test includes either order of the two
Boolean indices. The time intervals on a panel include both endpoints.
-/
namespace Lax610153.PositionTests
open Lax610153.Groups Lax610153.Transfer Lax610153.TimeRanges Lax610153.Walks
open Lax610153.Predecessor Lax610153.Subdivision Lax610153.Refinement

abbrev Link := Entry × Entry
variable {B : Cell} {A : Source B} {N : Layout B}

noncomputable def departs (A : Source B) (J : Link → Set ℝ) (z : Link) :=
  priorReading A z.1 '' J z

noncomputable def arrives (G : Children.Family A N) (J : Link → Set ℝ) (z : Link) :=
  G.clockAt z.2 '' J z

def doubles (G : Children.Family A N) (J : Link → Set ℝ) (V : Ranges) :=
  {p : Link × Link | p.1 ∈ links G ∧ p.2 ∈ links G ∧
    V.index p.1.2 = true ∧ V.index p.2.2 = false ∧ p.1.2.1 = p.2.2.1 ∧
    (arrives G J p.1 ∩ arrives G J p.2).Nonempty}

noncomputable def shared (G : Children.Family A N) (J : Link → Set ℝ) (p : Link × Link) :=
  priorReading A p.1.1 '' {x ∈ J p.1 | G.clockAt p.1.2 x ∈ arrives G J p.2}

def together (F : Walks.System) (u : Set Cell × ℝ) : Prop :=
  ∃ (v : Set Cell × ℝ) (l r : Bool), F (u,true) (v,l) ∧ F (u,false) (v,r)

structure TestPartition (G : Children.Family A N) (J : Link → Set ℝ) (R V : Ranges)
    (I : Set Cell → Set (Set ℝ)) : Prop where
  each : ∀ C ∈ A.U, ∀ W ∈ I C, W.Nonempty ∧ W.OrdConnected
  apart : ∀ C ∈ A.U, (I C).PairwiseDisjoint id
  cover : ∀ C ∈ A.U, ⋃₀ (I C) = Set.Icc (R.lo C) (R.hi C)
  link : ∀ C ∈ A.U, ∀ W ∈ I C, ∀ z ∈ links G, z.1.1 = C →
    W ⊆ departs A J z ∨ Disjoint W (departs A J z)
  same : ∀ C ∈ A.U, ∀ W ∈ I C, ∀ x ∈ W, ∀ y ∈ W,
    together (change G J R V) (C,x) ↔ together (change G J R V) (C,y)
  finite : {p : Set Cell × Set ℝ | p.1 ∈ A.U ∧ p.2 ∈ I p.1}.Finite
  count : {p : Set Cell × Set ℝ | p.1 ∈ A.U ∧ p.2 ∈ I p.1}.ncard ≤
    12 * (links G).ncard + 3 * A.U.ncard

end Lax610153.PositionTests
