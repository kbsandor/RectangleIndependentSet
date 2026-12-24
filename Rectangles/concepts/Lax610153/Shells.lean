import Lax610153.SegmentTrees

/-!
---
title: Shells and their central representatives
type: definition
---
Lines 1024–1032. A shell contains its ranked rectangle strictly.
Disjointness is required only for the independent witness family.
The orientation is chosen separately for each index.
-/
namespace Lax610153.Shells
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking
open Lax610153.Spines

def coordinates (I : Interval ℝ) : Set ℝ := {I.lo,I.hi,(I.lo+I.hi)/2}

structure ShellFamily {n : ℕ} (R : Fin n → Box ℕ) (S : Family n)
    (F : Region) (Q : Fin n → Box ℝ) : Prop where
  size : ∀ i, proper (Q i)
  encloses : ∀ i, closed (R i) ⊆ interior (boxSet (Q i))
  inside : ∀ i, boxSet (Q i) ⊆ interior F
  separate : (S : Set (Fin n)).PairwiseDisjoint (fun i => boxSet (Q i))
  x : (S : Set (Fin n)).PairwiseDisjoint (fun i => coordinates (Q i).x)
  y : (S : Set (Fin n)).PairwiseDisjoint (fun i => coordinates (Q i).y)

noncomputable def central (Q : Box ℝ) (ok : proper Q) (vertical : Bool) : Segment :=
  if vertical then ⟨true,Q.y.lo,Q.y.hi,(Q.x.lo+Q.x.hi)/2,ok.2⟩
  else ⟨false,Q.x.lo,Q.x.hi,(Q.y.lo+Q.y.hi)/2,ok.1⟩

end Lax610153.Shells
