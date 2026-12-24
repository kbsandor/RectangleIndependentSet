import Lax610153.Detours
import Lax610153.Winding

/-!
---
title: Geometry of a protected middle arc
type: definition
---
The original straight portions occupy Z. A detour or shortcut may
leave Z only on a fresh shell incident with it. Each end class still
appears just once. The chosen protection set D may be any subset
of the charged family U.
-/
noncomputable section
namespace Lax610153.Drawing
open Lax610153.Definitions Lax610153.Ranking Lax610153.Regions Lax610153.DiskCuts
open Lax610153.Guides Lax610153.Detours Lax610153.Shortcuts Lax610153.Shells
open scoped Classical

variable {n : ℕ}

structure Draw (P : Region) (V X : Family n) (Q : Fin n → Box ℝ)
    (U D : Family n) (p q : Point) (m : ℕ) (Z K : Region) : Prop where
  path : arc p q m K
  inside : K ⊆ P
  near : K ⊆ hull (fresh V Q P) Q Z
  marks : ∀ z ∈ K, z ∈ marked P V Q → z ∈ Z
  left : ∀ z ∈ K, related (fresh V Q P) Q p z → z = p
  right : ∀ z ∈ K, related (fresh V Q P) Q q z → z = q
  safe : ∀ i ∈ X \ (U \ D), Disjoint K (interior (boxSet (Q i)))
  hit : ∀ i ∈ U, (K ∩ boxSet (Q i)).Nonempty

def ArcCut (P : Region) (X : Family n) (Q : Fin n → Box ℝ)
    (U D : Family n) (p q : Point) (m : ℕ) :=
  ∃ K, arc p q m K ∧ K ⊆ P ∧ (∀ i ∈ X \ (U \ D), Disjoint K (interior (boxSet (Q i)))) ∧
    ∀ i ∈ U, (K ∩ boxSet (Q i)).Nonempty

end Lax610153.Drawing
