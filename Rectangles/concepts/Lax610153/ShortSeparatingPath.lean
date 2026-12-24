import Lax610153.Winding
import Lax610153.Detours

/-!
---
title: Short separating path
type: definition
---
A simple free arc, or a simple arc with two free approaches and a
middle section whose individual links meet at most one representative.
-/

namespace Lax610153.ShortSeparatingPath

open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking
open Lax610153.Spines Lax610153.LinkChains Lax610153.Guides
open Lax610153.Winding Lax610153.Detours Lax610153.GridNetwork Lax610153.DiskCuts
open scoped Classical

/-- The internal shells are the grouped shells strictly inside the disk.
The three sections are arcs with the indicated bounds, and their exact
union is itself a simple arc. -/
def HasPath {n : ℕ} (P : Region) (X : Family n) (Q : Fin n → Box ℝ)
    (S : Fin n → Segment) (T : Family n) (k : ℕ) : Prop :=
  ∃ p q, balanced P p q ∧
    ((∃ K, K ⊆ freePart P X Q ∧ arc p q 10 K) ∨
      ∃ a b A K D, arc p a 4 A ∧ arc b q 4 D ∧
        A ⊆ freePart P X Q ∧ D ⊆ freePart P X Q ∧
        (∀ i ∈ fresh X Q P, Disjoint A (boxSet (Q i)) ∧ Disjoint D (boxSet (Q i))) ∧
        K ⊆ P ∧
        (∀ i ∈ X \ fresh X Q P, ∀ z ∈ K ∩ boxSet (Q i), z = a ∨ z = b) ∧
        (∃ m ≤ (k+3)^2+1, ∃ x, axisChain P m x ∧ simpleChain m x ∧
          x 0 = a ∧ x m = b ∧ K = insert a (LinkChains.trace m x) ∧
          ∀ i < m, sparse S T (Set.uIcc (x i) (x (i+1)))) ∧
        arc p q ((k+3)^2+1+8) ((A ∪ K) ∪ D))

end Lax610153.ShortSeparatingPath
