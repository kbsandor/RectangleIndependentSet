import Lax610153.Strips
import Lax610153.Traversals

/-!
---
title: Reflections at stops and itinerary windows
type: definition
---
Close the partial matching by leaving an unpaired copy fixed.
Then switching to the other copy gives a permutation. Only the
prefix up to the first stop is traversed in a path strip. This
permutation also lets us read backward windows by reversal.
-/
namespace Lax610153.ItineraryWindows
open Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation Lax610153.Paths
open Lax610153.Bands Lax610153.Schedules
open scoped Classical

noncomputable def mate (P : Walks.System) (x : Tick) :=
  if h : ∃ y, P x y then h.choose else x

noncomputable def turn (P : Walks.System) (x : Tick) := other (mate P x)

noncomputable def route (P : Walks.System) (x : Tick) (i : ℕ) := (turn P)^[i] x

structure LocalMap (I : Set Tick) (f : Tick → Tick) : Prop where
  fixed : ∀ x ∈ I, ∀ y ∈ I, sameCopy (f x) (f y)
  read : ∃ c, Clock c ∧ ∀ x ∈ I, time (f x) = c (time x)

structure Windows (P : Walks.System) (F : Set (Set Tick)) (k : ℕ)
    (G : Set (Set Tick)) : Prop where
  tests : ∀ I ∈ G, ∀ i ≤ k, ∃ J ∈ F, ∀ x ∈ I, route P x i ∈ J
  maps : ∀ I ∈ G, ∀ i ≤ k, LocalMap I (fun x => route P x i)

def pull (f : Tick → Tick) (F : Set (Set Tick)) := (fun I => f ⁻¹' I) '' F

end Lax610153.ItineraryWindows
