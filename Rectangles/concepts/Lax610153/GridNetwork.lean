import Lax610153.IndexTree
import Lax610153.Guides

/-!
---
title: A boundary network for the winding argument
type: definition
---
The disk occupies the cells W. The sides contributed by clipping
are on its prescribed boundary. All other edges are supported on
a bounded number of lines inside one set meeting at most one
isolated representative.
-/
noncomputable section
namespace Lax610153.GridNetwork
open Lax610153.Definitions Lax610153.Regions Lax610153.CellGrid
open Lax610153.GridIndex Lax610153.Spines Lax610153.LinkChains
open scoped Classical

def usesAxes (X Y : Finset ℤ) (u v : Site) :=
  (u.1 = v.1 ∧ u.1 ∈ X) ∨ (u.2 = v.2 ∧ u.2 ∈ Y)

def sparse {ι : Type} (S : ι → Segment) (T : Finset ι) (A : Region) :=
  (T.filter fun i => (A ∩ points (S i)).Nonempty).card ≤ 1

structure Network {ι : Type} (f g : ℤ → ℝ) (W : Finset Site)
    (S : ι → Segment) (T : Finset ι) (k : ℕ)
    (G : Site → Site → Prop) : Prop where
  sym : ∀ x y, G x y → G y x
  cells : ∀ x y, G x y → ∃ A ⊆ W, edge A x y
  support : ∃ (X Y : Finset ℤ) (Z : Region), X.card ≤ k+3 ∧ Y.card ≤ k+3 ∧ sparse S T Z ∧
    ∀ x y, G x y → ¬edge W x y → usesAxes X Y x y ∧ Set.uIcc (node f g x) (node f g y) ⊆ Z

def cellClose (W : Finset Site) (fixed : Site → Prop) (label : Site → Color) :=
  ∀ p ∈ W, fixed p → fixed (east p) → fixed (east (north p)) → fixed (north p) →
    near (label p) (label (east (north p))) ∨ near (label (east p)) (label (north p))

def boundedWalk {ι : Type} (S : ι → Segment) (T : Finset ι) (P A : Region)
    (n : ℕ) (x : ℕ → Point) :=
  axisChain P n x ∧
  (∀ i < n, sparse S T (Set.uIcc (x i) (x (i+1))) ∧
    Disjoint (Set.uIcc (x i) (x (i+1)) \ {x i,x (i+1)}) A) ∧
  ∀ i, 0 < i → i < n → x i ∉ A

end Lax610153.GridNetwork
