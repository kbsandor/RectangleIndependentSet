import Lax610153.Drawing

/-!
---
title: Disk faces after a simple rectilinear arc
type: definition
---
The geometric obligation in lines 1238–1244 allows intermediate
contacts with the old boundary, including intervals of overlap.
Each face uses old boundary from just one of the two intervals
between the endpoints, apart from the cut itself. There are no
shells, tolerances, link estimates or complexity bounds in this
statement.
-/
namespace Lax610153.DiskFaces
open Lax610153.Definitions Lax610153.Regions Lax610153.Detours

structure Faces (P K : Region) (p q : Point) (J : Finset Region) : Prop where
  ne : J.Nonempty
  sub : ∀ C ∈ J, C ⊆ P
  cover : ∀ z ∈ P, ∃ C ∈ J, z ∈ C
  apart : (J : Set Region).PairwiseDisjoint interior
  disks : ∀ C ∈ J, IsDisk C
  conn : ∀ C ∈ J, IsPreconnected (interior C)
  front : ∀ C ∈ J, frontier C ⊆ frontier P ∪ K
  avoid : ∀ C ∈ J, Disjoint K (interior C)
  inheritSide : ∀ A B : Region, IsClosed A → IsClosed B → A ∪ B = frontier P →
    A ∩ B = {p,q} → IsPreconnected A → IsPreconnected B →
    ∀ C ∈ J, frontier C ⊆ A ∪ K ∨ frontier C ⊆ B ∪ K

def DiskSplitting : Prop :=
  ∀ {P K : Region} {p q : Point} {m : ℕ}, IsDisk P →
    p ∈ frontier P → q ∈ frontier P → p ≠ q → arc p q m K → K ⊆ P →
    ∃ J, Faces P K p q J

end Lax610153.DiskFaces
