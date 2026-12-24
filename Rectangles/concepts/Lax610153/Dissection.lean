import Lax610153.Regions
import Lax610153.DynamicProgram

/-!
---
title: Dissections and their comparison sets
type: definition
---
A finite tree isolates a family if its members lie strictly inside
distinct leaves. Each step charges the parent and all immediate children,
including a leaf's own boundary. Only the family being compared must
be independent. Every region's state is computed using the whole input.
-/

namespace Lax610153.Dissection
open Lax610153.Ranking Lax610153.Definitions Lax610153.Regions
open Lax610153.DynamicProgram Lax263307.WeightedIndependentSet

variable {n : ℕ} (B : Fin n → Box ℕ) (W : ℕ)

/-- Strict containment of the entire ranked closed rectangle. -/
noncomputable def inside (P : Region) : Family n := by
  classical
  exact Finset.univ.filter (fun i => closed (B i) ⊆ interior P)

inductive Isolates : Region → Family n → Prop
  | leaf (P : Region) (S : Family n) (disk : IsDisk P) (budget : sides P ≤ W)
      (small : S.card ≤ 1) (within : S ⊆ inside B P) : Isolates P S
  | split (P : Region) (children : Finset Region) (T : Region → Family n)
      (disk : IsDisk P) (nonempty : children.Nonempty)
      (sub : ∀ Q ∈ children, Q ⊆ P)
      (cover : ∀ p ∈ P, ∃ Q ∈ children, p ∈ Q)
      (apart : (children : Set Region).PairwiseDisjoint interior)
      (budget : sides P + (∑ Q ∈ children, sides Q) ≤ W)
      (next : ∀ Q ∈ children, Isolates Q (T Q)) :
      Isolates P (children.biUnion T)

/-- A finite description table is exact after merging identical pairs. -/
def Enumerates (F : Region) (D : Descriptions n) : Prop :=
  ∀ X j, (X, j) ∈ D ↔ X ≠ ∅ ∧ j ≤ W ∧
    ∃ P : Region, IsRegion P ∧ P ⊆ F ∧ sides P = j ∧ inside B P = X

/-- The comparison property for one ranked instance. -/
def Structural (F : Region) (w : Fin n → ℚ) (ε : ℚ) : Prop :=
  ∀ S : Family n, (graph B).IsIndepSet S →
    ∃ T ⊆ S, (1 - ε) * weight w S ≤ weight w T ∧ Isolates B W F T

/-- The geometric obligation for boxes on the working grid. Ranking
establishes positivity of these working boxes before geometry is used. -/
def GridDissectionBound (ε : ℚ) (bound : ℕ) : Prop :=
  ∀ {n : ℕ} (R : Fin n → Box ℕ), (∀ i, proper (R i)) →
    ∀ w : Fin n → ℚ, (∀ i, 0 ≤ w i) →
    ∀ F, IsFrame R F → Structural R bound F w ε

/-- The uniform geometric obligation at fixed accuracy and boundary budget. -/
def DissectionBound (ε : ℚ) (bound : ℕ) : Prop :=
  ∀ {m : ℕ} (a : Bool) (R : Fin m → Box ℚ), (∀ i, proper (R i)) →
    ∀ w : Fin m → ℚ, (∀ i, 0 ≤ w i) →
    ∀ F, IsFrame (rankBox a R) F → Structural (rankBox a R) bound F w ε

/-- Section 3's explicit choice, for accuracy 1/k and ρ = 1/(64k). -/
def width (k : ℕ) : ℕ :=
  let m := 16 * (64 * k)
  let s := 40 * (64 * k)
  let K := (20 * s^3)^m
  let C := (m * s * K)^128
  let a := 8 * C^2 * (64 * k)
  2^(130 * a)

/-- The uniform geometric statement proved by dissection_theorem. -/
def DissectionTheorem : Prop :=
  ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ k ≥ k₀, DissectionBound (1 / (k : ℚ)) (width k)

end Lax610153.Dissection
