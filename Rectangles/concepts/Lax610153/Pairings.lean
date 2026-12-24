import Lax610153.Transport

/-!
---
title: Pairing the two sides of newly marked spines
type: definition
---
The positive side is the source of the directed graph. Its inverse
allows passage in the opposite direction. N contains the previous
marked rods and M contains the current marked rods.
-/

namespace Lax610153.Pairings
open Lax610153.Transfer Lax610153.Schedules Lax610153.Copies
open Lax610153.Extensions Lax610153.Groups Lax610153.Arms Lax610153.Panels
open Lax610153.Transport

def opposite (N : Set Rod) (U : Set (Set Cell)) (P : Set Cell → Set Rod) : Set (Entry × Entry) :=
  {z | z.1 ∈ entries U P ∧ z.2 ∈ entries U P ∧ z.1.2 = z.2.2 ∧
    z.1.2 ∉ N ∧ (physical z.1).2 = true ∧ (physical z.2).2 = false ∧ (common z).Nonempty}

def twins (M : Set Rod) (E : Set Stroke) (C K : Set Cell) (w u : Stroke) : Prop :=
  w ∈ E ∧ u ∈ E ∧ w.tip.rod = u.tip.rod ∧ w.tip.rod ∉ M ∧
  w.tip.high = true ∧ u.tip.high = false ∧
  ∃ x, AtBase M w.tip.rod x ∧ supported w.tip x (area C) ∧ supported u.tip x (area K)

def doubleSites (M : Set Rod) (E : Set Stroke) (z : Entry × Entry) : Set ℝ :=
  {t ∈ common z | ∃ w u, twins M E z.1.1 z.2.1 w u ∧
    w.tip.rod.bar.level = t ∧ z.1.2.label = w.tip.rod.label}

structure NewPairs (N M : Set Rod) (E : Set Stroke) (U : Set (Set Cell))
    (P : Set Cell → Set Rod) (times : Set Cell → Stroke → ℝ)
    (read : Entry → ℝ → ℝ) (H : Entry × Entry → Set ℝ) : Prop where
  finite : (opposite N U P).Finite
  count : (opposite N U P).ncard ≤ 4 * U.ncard
  hull : ∀ z ∈ opposite N U P, Hull (doubleSites M E z) (H z) ∧ H z ⊆ common z
  maps : ∀ z ∈ opposite N U P, Correspondence (read z.1) (read z.2) (H z)
  matching : PartialMatching (graphOf (opposite N U P) H read read)
  actual : ∀ C ∈ U, ∀ K ∈ U, ∀ w u, twins M E C K w u →
    ∀ i ∈ M, i ∉ N → i.label = w.tip.rod.label →
    i ∈ P C ∧ i ∈ P K ∧ graphOf (opposite N U P) H read read ((C,i),times C w) ((K,i),times K u)

end Lax610153.Pairings
