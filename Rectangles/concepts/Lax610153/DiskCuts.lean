import Lax610153.PreparedShells
import Lax610153.Dissection

/-!
---
title: Local disk cuts for the rectangle lift
type: definition
---
Revised TeX 1064–1263. The local statement concerns one disk at a
time. It asks for full straight passages before detours and for the
partition after protecting a prescribed set of heavy shells. Neither
a weight estimate nor recursion is part of the geometric input.
-/
noncomputable section
namespace Lax610153.DiskCuts
open Lax610153.Definitions Lax610153.Ranking Lax610153.Regions
open Lax610153.Spines Lax610153.Shells Lax610153.SegmentTrees
open Lax610153.PreparedShells Lax610153.Dissection
open scoped Classical

variable {n : ℕ} {R : Fin n → Box ℕ} {V : Family n} {F : Region} {Q : Fin n → Box ℝ}

def fresh (V : Family n) (Q : Fin n → Box ℝ) (P : Region) : Family n :=
  V.filter fun i => boxSet (Q i) ⊆ interior P

/-- One partition. A child may already be a leaf enclosing the
ranked rectangle even when it does not contain its entire shell.
Every charged shell has a point outside all open children. -/
structure Partition (R : Fin n → Box ℕ) (Q : Fin n → Box ℝ)
    (W cap : ℕ) (P : Region) (X U D : Family n)
    (children : Finset Region) (Y : Region → Family n) : Prop where
  ne : children.Nonempty
  sub : ∀ K ∈ children, K ⊆ P
  cover : ∀ p ∈ P, ∃ K ∈ children, p ∈ K
  apart : (children : Set Region).PairwiseDisjoint interior
  disks : ∀ K ∈ children, IsDisk K
  cost : sides P + (∑ K ∈ children, sides K) ≤ W
  survive : X \ (U \ D) ⊆ children.biUnion Y
  touch : ∀ i ∈ U, ∃ p ∈ boxSet (Q i), ∀ K ∈ children, p ∉ interior K
  current : ∀ K ∈ children, Y K ⊆ X
  next : ∀ K ∈ children,
    ((Y K).card ≤ 1 ∧ Y K ⊆ inside R K) ∨
    ((∀ i ∈ Y K, boxSet (Q i) ⊆ K) ∧ sides K ≤ cap ∧
      (Y K ≠ X ∨ sides K < sides P))

/-- The empty list of runs permits lossless cuts and direct isolation.
The parameter B bounds the number of links before shortcuts. -/
def LocalCuts (h : ShellFamily R V F Q) (b : Fin n → Bool) (T : Family n)
    (B q W : ℕ) : Prop :=
  ∃ cap : ℕ, 8 ≤ cap ∧ cap ≤ W ∧
    ∀ (P : Region) (X : Family n), IsDisk P → P ⊆ F → sides P ≤ cap →
      X ⊆ V → (∀ i ∈ X, boxSet (Q i) ⊆ P) → fresh V Q P ⊆ X →
      2 ≤ X.card →
      ∃ (runs : Finset (Family n)) (U : Family n),
        (runs : Set (Family n)).PairwiseDisjoint id ∧ runs.biUnion id = U ∧
        runs.card ≤ 3*B ∧ U ⊆ fresh V Q P ∧
        (∀ A ∈ runs, ∃ s, Passage h b T A s) ∧
        ∀ D ⊆ U, D.card ≤ q →
          ∃ children Y, Partition R Q W cap P X U D children Y

/-- A uniform geometric statement. The constant can absorb all
fixed factors in the walk length and the partition cost. -/
def DiskCutBound : Prop :=
  ∃ c : ℕ, 0 < c ∧ ∀ {m : ℕ} {A : Fin m → Box ℕ} {S : Family m}
    {P : Region} {Z : Fin m → Box ℝ}, (∀ i, proper (A i)) → IsFrame A P →
    ∀ (h : ShellFamily A S P Z) (b : Fin m → Bool) (T : Family m), T ⊆ S →
      ∀ (k q : ℕ), 0 < k → isolates (fun i => central (Z i) (h.size i) (b i)) T P k →
        let B := c*k^4
        LocalCuts h b T B q (c*(B+q)^2)

end Lax610153.DiskCuts
