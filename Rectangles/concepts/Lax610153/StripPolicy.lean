import Lax610153.ReturnTests
import Lax610153.Levels

/-!
---
title: A finite alphabet policy for successive drawings
type: definition
---
Choose one distinct color per interval of an actual chart. The size
parameter bounds the palette along a finite list of thresholds.
Each symbol records the incoming and outgoing sides of a new
traversal and their two old itineraries. The return test runs on the
matching after omission and before the local deletions.
-/
namespace Lax610153.StripPolicy
open Lax610153.TimeRanges Lax610153.Walks Lax610153.Paths Lax610153.Groups
open Lax610153.ItineraryWindows Lax610153.Readings Lax610153.Traversals
open Lax610153.Orientation Lax610153.Bands Lax610153.ReturnTests Lax610153.Extensions
open Lax610153.WindowTests Lax610153.Availability Lax610153.Spines
open Lax610153.Levels Lax610153.Versions
open scoped Classical

def ColorsWithin (D : Set Tick) (P : Walks.System) (N z : ℕ) (f : Tick → Fin (N+1)) :=
  ∃ G, Charts D P G ∧ G.ncard ≤ z ∧
    (∀ I ∈ G, ∀ x ∈ I, ∀ y ∈ I, f x = f y) ∧
    ∀ x ∈ D, ∀ y ∈ D, f x = f y → constantOn G x y

abbrev Colors (D : Set Tick) (P : Walks.System) (N : ℕ) := ColorsWithin D P N N

/-- Minimize the number of chart intervals independently of the global palette. -/
noncomputable def paint (D : Set Tick) (P : Walks.System) (N : ℕ) : Tick → Fin (N+1) :=
  if e : ∃ z, ∃ f, ColorsWithin D P N z f then (Nat.find_spec e).choose else fun _ => 0

abbrev Letters (N k : ℕ) := Symbol k (Fin (N+1))
abbrev Codes (N k s : ℕ) := Alphabet s (Letters N k)

def domainOf (U : Set (Set Cell)) (V : Ranges) :=
  {x : Tick | x.1.1 ∈ U ∧ time x ∈ Set.Icc (V.lo x.1.1) (V.hi x.1.1)}

variable {m s : ℕ} {ι : Type} {S : ι → Segment} {B : Cell}

noncomputable def letters (N k : ℕ) (D : Set Tick) (P F E : Walks.System)
    (U : Systems m) (w : Tick → Fin m) (v : Fin m) :=
  symbol (prior F E U w v) (paint D P N) k

noncomputable def policyFor (N k : ℕ) : Policy S B m s (Codes N k s) :=
  fun h _ _ G H J L V _ w =>
    let F := change G J h.book.R V
    let E := fresh G H L V
    let P := joined F h.book.P E
    actualTests s F E h.book.U w (letters N k (domainOf G.U V) P F E h.book.U w)

def palette (M l : ℕ) := 96 * (60000 ^ l * (1 + M))

end Lax610153.StripPolicy
