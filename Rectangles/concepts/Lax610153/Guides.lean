import Lax610153.LinkChains
import Lax610153.DiskCuts
import Lax610153.GridIndex

/-!
---
title: Prescribed points and their routes to the disk boundary
type: definition
---
At a nonfresh current shell a point in its open interior has no
free approach. Its label is taken from a contact on the same shell.
A free walk can approach a current shell only on its perimeter.
-/
noncomputable section
namespace Lax610153.Guides
open Lax610153.Definitions Lax610153.Ranking Lax610153.Regions
open Lax610153.DiskCuts Lax610153.LinkChains Lax610153.GridIndex
open scoped Classical

variable {n : ℕ}

def freePart (P : Region) (X : Family n) (Q : Fin n → Box ℝ) : Region :=
  P \ ⋃ i ∈ X, interior (boxSet (Q i))

def marked (P : Region) (V : Family n) (Q : Fin n → Box ℝ) : Region :=
  frontier P ∪ ⋃ i ∈ V \ fresh V Q P, boxSet (Q i)

structure Guide (P : Region) (V X : Family n) (Q : Fin n → Box ℝ) (y : Point → Point) : Prop where
  onBoundary : ∀ p ∈ frontier P, y p = p
  target : ∀ p ∈ P ∩ marked P V Q, y p ∈ frontier P
  approach : ∀ p ∈ freePart P X Q ∩ marked P V Q, reaches (freePart P X Q) 4 p (y p)
  shell : ∀ i ∈ X, ∀ p ∈ boxSet (Q i) ∩ marked P V Q, y p ∈ boxSet (Q i)

def shortRoutes (P : Region) (X : Family n) (Q : Fin n → Box ℝ) (c : Point → Color) : Prop :=
  ∀ p ∈ frontier P, ∀ q ∈ frontier P, reaches (freePart P X Q) 10 p q → near (c p) (c q)

end Lax610153.Guides
