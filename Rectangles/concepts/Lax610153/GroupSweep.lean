import Lax610153.Overlay

/-!
---
title: A concatenated sweep and its group partition
type: definition
---
The indices in V have survived the current geometric and pairing
deletions. The prefix cost is incurred only at selected cuts. The
geometric clauses here are proved for actual ordered strip components.
-/
namespace Lax610153.GroupSweep
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.Spines
open Lax610153.SweepCharges Lax610153.SegmentTrees

variable {ι : Type} {B : Box ℝ}

structure Swept (S : ι → Segment) (V : Finset ι) (k d : ℕ) (P : Region) : Prop where
  shape : IsRegion P
  price : sides P ≤ k
  sweep : ∃ U : Set Region, (∀ R ∈ U, IsRegion R ∧ R ⊆ P ∧ sides R ≤ k) ∧
    (∀ R ∈ U, ∀ T ∈ U, R ⊆ T ∨ T ⊆ R) ∧
    (∃ Z : Set ℝ, Z.Countable ∧ ∀ p ∈ interior P, p.1 ∉ Z → p.2 ∉ Z →
      ∃ R ∈ U, p ∈ frontier R) ∧
    ∀ R ∈ U, ∃ E : Finset ι, E.card ≤ k*d ∧ ∀ i ∈ V, i ∉ E → respects (S i) R

structure Packed (B : Box ℝ) (S : ι → Segment) (V : Finset ι) (k d : ℕ)
    (F : Finset Region) : Prop where
  sweep : ∀ P ∈ F, Swept S V k d P
  connected : ∀ P ∈ F, IsConnected (interior P)
  cover : (⋃ P ∈ F, P) = boxSet B
  apart : (F : Set Region).PairwiseDisjoint interior
  located : ∀ i ∈ V, ∃ P ∈ F, points (S i) ⊆ interior P

end Lax610153.GroupSweep
