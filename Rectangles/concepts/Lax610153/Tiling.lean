import Lax610153.Extensions

/-!
---
title: Rectangles bounded by the extended drawing
type: definition
---
A wall point inside the frame has a straight open segment of wall
through it in at least one direction. A tile is a positive rectangle
with clear interior and all four sides on the walls.
-/

namespace Lax610153.Tiling
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions

def Through (W : Region) (p : Point) : Prop :=
  (∃ l r : ℝ, l < p.1 ∧ p.1 < r ∧ ∀ x ∈ Set.Ioo l r, (x, p.2) ∈ W) ∨
  (∃ l r : ℝ, l < p.2 ∧ p.2 < r ∧ ∀ y ∈ Set.Ioo l r, (p.1, y) ∈ W)

def NoEnds (B : Box ℝ) (W : Region) : Prop :=
  ∀ p ∈ openBox B, p ∈ W → Through W p

def shadow (W : Region) (a b : ℝ) : Set ℝ :=
  {y | ∃ x ∈ Set.Ioo a b, (x,y) ∈ W}

structure Tile (B : Box ℝ) (W : Region) (R : Box ℝ) : Prop where
  size : proper R
  inside : boxSet R ⊆ boxSet B
  empty : Disjoint (openBox R) W
  sides : rim R ⊆ W

structure Tiled (B : Box ℝ) (W : Region) : Prop where
  finite : {R | Tile B W R}.Finite
  disjoint : {R | Tile B W R}.PairwiseDisjoint openBox
  cover : ∀ p ∈ boxSet B, ∃ R, Tile B W R ∧ p ∈ boxSet R

end Lax610153.Tiling
