import Lax610153.Provisional
/-!
---
title: Transfers that are injective on time copies
type: definition
---
A time copy has a designated port and a real time. The copy matching
uses the same physical coordinate in both tilings. Its graph need not
preserve positions until the sources and orders have been reconciled.
-/
namespace Lax610153.Transport
open Lax610153.Transfer Lax610153.Schedules Lax610153.Copies
open Lax610153.Sweeps Lax610153.Extensions Lax610153.Groups
open Lax610153.Panels Lax610153.Arms

def Live (Z : Set (Entry × Entry)) (H : Entry × Entry → Set ℝ) : Set (Entry × Entry) :=
  {z ∈ Z | (H z).Nonempty}

def Correspondence (f g : ℝ → ℝ) (H : Set ℝ) : Prop :=
  ∃ k : ℝ → ℝ, Clock k ∧ piecewise k ∧ (∀ t, k (f t) = g t) ∧
    Set.BijOn k (f '' H) (g '' H) ∧
    (H = ∅ ∨ ∃ a b c d : ℝ, a ≤ b ∧ c ≤ d ∧ f '' H = Set.Icc a b ∧ g '' H = Set.Icc c d)

structure CopyTransfer (M : Set Rod) (E E' : Set Stroke) (U V : Set (Set Cell))
    (P P' : Set Cell → Set Rod) (times times' : Set Cell → Stroke → ℝ)
    (read read' : Entry → ℝ → ℝ) (H : Entry × Entry → Set ℝ) : Prop where
  finite : (overlaps U P V P').Finite
  count : (overlaps U P V P').ncard ≤ 2 * U.ncard + 2 * V.ncard
  hull : ∀ z ∈ overlaps U P V P', Hull (sites M E z) (H z) ∧ H z ⊆ common z
  disjoint : ∀ z ∈ overlaps U P V P', ∀ y ∈ overlaps U P V P',
    physical z.1 = physical y.1 → z ≠ y → Disjoint (H z) (H y)
  maps : ∀ z ∈ overlaps U P V P', Correspondence (read z.1) (read' z.2) (H z)
  matching : PartialMatching (graphOf (overlaps U P V P') H read read')
  actual : ∀ w ∈ E, w.tip.rod ∉ M → ∀ x, AtBase M w.tip.rod x →
    ∀ C ∈ U, ∀ K ∈ V, supported w.tip x (area C) → supported w.tip x (area K) →
    ∃ v ∈ E', v.tip = w.tip ∧ ∃ i ∈ P C, i ∈ P' K ∧ i.label = w.tip.rod.label ∧
      graphOf (overlaps U P V P') H read read' ((C,i),times C w) ((K,i),times' K v)

end Lax610153.Transport
